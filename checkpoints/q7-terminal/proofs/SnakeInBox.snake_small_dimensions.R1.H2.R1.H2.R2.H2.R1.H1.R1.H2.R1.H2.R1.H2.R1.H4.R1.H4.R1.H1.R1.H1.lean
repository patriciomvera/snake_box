import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4399639) (leaf 643768717489364360317315907589)) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 21441080778755)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 648721082183211673325238550535) (leaf 4260103))) (.fork (leaf 4309255) (.fork (leaf 13745036271623) (leaf 22541129293831))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 9346855575561) (.fork (leaf 18143082831881) (leaf 44532435656719))) (.fork (leaf 79716807745551) (.fork (leaf 18143082815497) (leaf 44532435656717))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44532435656713) (leaf 79716807745545)) (.fork (leaf 79720029102097) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 4227345) (leaf 4260113))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342033) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533))) (.fork (leaf 4325653) (.fork (leaf 47832447000599) (leaf 688339998553290462583100424198))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325655) (leaf 84114317434889)) (.fork (leaf 84116464934935) (.fork (leaf 84114854322197) (leaf 84114317418505)))) (.fork (.fork (leaf 84116464934933) (.fork (leaf 84114854322185) (leaf 84118612484121))) (.fork (leaf 84118612418569) (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260121) (.fork (leaf 85214231765019) (leaf 85216110813211))) (.fork (leaf 85216110829595) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236557))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524)) (.fork (leaf 34636831121435) (.fork (leaf 34636696870935) (leaf 34636696870927)))) (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 53330676293657))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 34638307647527)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 31338833174565))) (.fork (leaf 57727112241189) (.fork (leaf 31338833174537) (leaf 57727112241161))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57728185999397) (.fork (leaf 57727112224777) (leaf 57728185999369))) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4358443))) (.fork (leaf 4374827) (.fork (leaf 95111044505643) (leaf 95110776053797))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071037453))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4358445) (leaf 61026049810471)))) (.fork (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 34637770711055))) (.fork (leaf 61027123585063) (.fork (leaf 61027123585039) (leaf 96214717030447))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4358447))) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (leaf 63225610018867) (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453)))) (.fork (.fork (leaf 4374837) (.fork (leaf 34638307680295) (leaf 65425170161715))) (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 100609005346855))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100609542250535) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 35738356228151) (leaf 4210999)))) (.fork (.fork (leaf 4358455) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (leaf 31339772813337) (.fork (leaf 35737953558569) (leaf 35737953558553))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339772715033) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 772530199529254877038446444568)))) (.fork (.fork (leaf 772530199529286403885239795736) (.fork (leaf 4227385) (leaf 4325689))) (.fork (leaf 34638576115739) (.fork (leaf 34638576050203) (leaf 67624193450011))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 12, 60, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638307647519))) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 4260159) (leaf 4358463)))) (.fork (.fork (leaf 35738356260897) (.fork (leaf 35738356228129) (leaf 70922862583865))) (.fork (leaf 35738222010401) (.fork (leaf 70922862534689) (leaf 792339658304644127970357018656))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 64] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 802244386511778662864833232900) (leaf 802244385921482852506127581188))) (.fork (leaf 4227397) (.fork (leaf 56630687948871) (leaf 47834057990151)))) (.fork (.fork (leaf 817101480593356629586108497930) (.fork (leaf 4309323) (leaf 4391243))) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209390692394298373619726))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62128917192721)))) (.fork (.fork (leaf 831958574084535202057401466896) (.fork (leaf 831958574674898568059919368264) (leaf 4342097))) (.fork (leaf 4391249) (.fork (leaf 50033618231379) (leaf 48934106603603))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933972254741) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 68727329235029)))) (.fork (.fork (leaf 846815668756404478286534066198) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815668756404478836625522758) (leaf 4211031))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106603545) (leaf 67626206978075)) (.fork (leaf 52232909905947) (.fork (leaf 50033349713947) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 68725718605909) (leaf 68725718556701))) (.fork (leaf 861672761804897222335639683100) (.fork (leaf 4391261) (leaf 52232909938767))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52232641437727) (.fork (leaf 866625127531766708720460480542) (leaf 4391263))) (.fork (leaf 4366867) (.fork (leaf 124801482793059) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 61029942616163)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 891386950410734484999132217384) (leaf 891386950410734484999266435112))) (.fork (leaf 891386950410702958152473182248) (.fork (leaf 4260201) (leaf 4276585))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 62129722712109)))) (.fork (.fork (leaf 68726792478765) (.fork (leaf 68727060930605) (leaf 68726792429613))) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 69826572574823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 62129856700463) (.fork (leaf 70926084202601) (leaf 62129722695761)))) (.fork (.fork (leaf 70926084153425) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 67627817787491))) (.fork (leaf 67627683438675) (.fork (leaf 68727329415253) (leaf 68727329415221))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 926053502972490749277473914934) (leaf 4325751)))) (.fork (.fork (leaf 4301323) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 68727732068443))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595)))) (.fork (.fork (leaf 137997098901563) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4391293) (.fork (leaf 69827243663423) (leaf 4235779)))) (.fork (.fork (leaf 70927023841345) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 70926889394241) (.fork (leaf 950815326183454877938036244544) (leaf 4358529))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 74225961426947) (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4473221) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4505991)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 970605443289473469417939566600))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 88520954880137) (.fork (leaf 101716168220809) (leaf 4456841))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 96216999387271))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 78, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113809185431687) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4505999) (.fork (leaf 4538767) (leaf 4571535))) (.fork (leaf 114908697059465) (.fork (leaf 114909770817673) (leaf 88520417943569)))) (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4522389))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)) (.fork (leaf 101717107744919) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4522391) (.fork (leaf 88520954929301) (leaf 88520954929289))) (.fork (leaf 119307817394327) (.fork (leaf 88520954912905) (leaf 88520954912793))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101715631349897) (.fork (leaf 88520954814489) (leaf 119309428072601))) (.fork (leaf 101715631349785) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 1010224360840251973481320841352) (leaf 106115288539289))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709622067353) (leaf 4424089)) (.fork (leaf 4473241) (.fork (leaf 4538777) (leaf 4571545)))) (.fork (.fork (leaf 87421711769627) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571547) (.fork (leaf 1020129090227928585098253926428) (leaf 105014166282395))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766))) (.fork (leaf 4489631) (.fork (leaf 123705863954585) (leaf 123705863954577))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 1044890913106887354177939357734))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902)) (.fork (leaf 101717107876007) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4555175) (.fork (leaf 4571559) (leaf 97318121824393))) (.fork (leaf 128104447402121) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 68] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 136904835539113) (leaf 4424105)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (leaf 130303738880045) (.fork (leaf 105015105871919) (leaf 131403384938639)))) (.fork (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407727) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 102816619585587))) (.fork (leaf 133602945163315) (.fork (leaf 101717107974323) (leaf 99517816021045)))) (.fork (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (.fork (leaf 4440501) (leaf 100617327796375)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 135801968320567) (leaf 1084509830362486425114991837238))) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735))) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 101716973658265) (leaf 136901614280873)))) (.fork (.fork (leaf 136901614280857) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 105016045559963))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 95, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 106115557187757) (leaf 103916399665325))) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 103915996946589)))) (.fork (.fork (leaf 139100905971885) (.fork (leaf 140200686117051) (leaf 106115691372719))) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 140200686117023))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200551866551) (leaf 140200551866543)) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223)))) (.fork (.fork (leaf 141304358510783) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))) (.fork (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 114912724066501)))) (.fork (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (leaf 119311441666247) (.fork (leaf 4407751) (leaf 4473287)))) (.fork (.fork (leaf 4587975) (.fork (leaf 128106595147973) (leaf 1129071441495734758279226654792))) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (.fork (leaf 136904835801289) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 4407755) (leaf 4489675))) (.fork (leaf 4506059) (.fork (leaf 4538827) (leaf 4587979)))) (.fork (.fork (leaf 121509793849541) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (.fork (leaf 4587981) (leaf 122609439695047))) (.fork (leaf 113813078204559) (.fork (leaf 122609439694991) (leaf 1143928535577249675704961974350))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558))) (.fork (leaf 123710025113807) (.fork (leaf 4407759) (leaf 4506063)))) (.fork (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 132505178595533))) (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 132505178595529))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 1148880899717676649354309533776))) (.fork (leaf 4587985) (.fork (leaf 1153833264669805403740172337234) (leaf 4587987)))) (.fork (.fork (leaf 134705007206597) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660))) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 122609976533143) (leaf 1163737994057491022557568221270))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441764553) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 122610379350171))) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 122610245001371)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 123709890977997))) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890863261) (leaf 123710025195727)) (.fork (leaf 140202833862875) (.fork (leaf 140202833862871) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699612367))) (.fork (leaf 141304358772959) (.fork (leaf 123710025212065) (leaf 1188499817268446144018875940960))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 129207986053219) (leaf 133606166782051)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 133606435217507)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 134706081079523))) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127008828350631) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 136904835670185) (.fork (leaf 1208304440598833875863278518376) (leaf 141303956250857)))) (.fork (.fork (leaf 4473321) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (leaf 140203773485263) (.fork (leaf 140203773452495) (leaf 140203773255855))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358904047) (.fork (leaf 132507192074417) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 88] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005152948451)))) (.fork (.fork (leaf 134706483716275) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205941))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641074869) (.fork (leaf 1238016210652010589123188785268) (leaf 1238016210762704572061983604852))) (.fork (leaf 4424181) (.fork (leaf 4473333) (leaf 140204444672243)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 140204310421687) (.fork (leaf 140204310323383) (leaf 141304358969591))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775554793) (leaf 136905641238745)) (.fork (leaf 141303956185273) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204713140467)))) (.fork (.fork (leaf 140204713140459) (.fork (leaf 140204713140443) (leaf 140204713140411))) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791611))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578693311) (.fork (leaf 140204310388959) (leaf 140204310388927))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204310257855) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678))) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 4489727)))) (.fork (.fork (leaf 4522495) (.fork (leaf 141304359002337) (leaf 141304358969585))) (.fork (leaf 141304358969569) (.fork (leaf 141304358969537) (leaf 141304358904033))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224751841) (.fork (leaf 141303956250849) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1089541))) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))) (.fork (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489))) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209))) (.fork (leaf 1728595) (.fork (leaf 1794139) (leaf 1810525))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771))) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 84122370514961) (.fork (leaf 99515533533201) (leaf 100615045177361)))) (.fork (.fork (leaf 137998441078801) (.fork (leaf 96217535471641) (leaf 99516070404121))) (.fork (leaf 100615582048281) (.fork (leaf 137998977949721) (leaf 138000454344751))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 26 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 22 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 11 26 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100617461096501) (.fork (leaf 138000856997941) (leaf 9663807499))) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 12214951990))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 19 0 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323))))) :=
  ⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 37 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩,⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644137080) (.fork (leaf 9866182672) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336))))) :=
  ⟨⟨⟨(jointC h 4 1 59 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩,⟨(jointC h 7 0 35 0 (by decide)),⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116557896908816) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 1204259) (leaf 11275493416)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13422977096))))) :=
  ⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16644202616)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12214255651) (leaf 12215148598))))) :=
  ⟨⟨⟨(jointC h 8 1 37 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 19 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩,⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 13825761358) (leaf 14227767331))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16643981347))))) :=
  ⟨⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 37 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644333688) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 105564391079976) (leaf 109962437656616)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 98967723868206))))) :=
  ⟨⟨⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩,⟨(jointC h 19 0 26 0 (by decide)),⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 37 0 (by decide)),⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩,⟨(jointC h 19 0 55 0 (by decide)),⟨(jointC h 19 0 59 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))) (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 136351119769646))))) :=
  ⟨⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 12080144436))) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 13087719478))))) :=
  ⟨⟨⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩,⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 12885450816))) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 112163071557696))))) :=
  ⟨⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 55 0 (by decide)),⟨(jointC h 26 0 59 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))))) :=
  ⟨⟨⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩,⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 31 0 59 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 35 0 (by decide)),⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 113263388508236))))) :=
  ⟨⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 32 0 59 0 (by decide)),⟨(jointC h 32 1 59 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩,⟨(jointC h 35 0 55 0 (by decide)),⟨(jointC h 35 0 59 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131955086458956) (.fork (leaf 136353133035596) (leaf 116562057658446))) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 131955623329876)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 131955757547606) (leaf 136353804124246))) (.fork (leaf 136355548954736) (.fork (leaf 2236427) (leaf 2433035))))) :=
  ⟨⟨⟨(jointC h 37 0 55 0 (by decide)),⟨(jointC h 37 0 59 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 59 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩,⟨(jointC h 55 0 59 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2465803) (leaf 2482187)) (.fork (leaf 2482315) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (leaf 2629771) (.fork (leaf 3022859) (leaf 3121163))) (.fork (leaf 3121291) (.fork (leaf 3285131) (leaf 3350667))))) :=
  ⟨⟨⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 1 22 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩⟩,⟨(endpointC h 4 1 61 0 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481739) (.fork (leaf 3678347) (leaf 3776523))) (.fork (leaf 3776651) (.fork (leaf 3793035) (leaf 3940363)))) (.fork (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4136971))) (.fork (leaf 4137099) (.fork (leaf 19932512272) (leaf 21543125008))))) :=
  ⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩,⟨(endpointC h 4 1 37 1 (by decide)),⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 0 59 1 (by decide))⟩⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764350480) (leaf 25569656848)) (.fork (leaf 28522446864) (.fork (leaf 30133059600) (leaf 30669930512)))) (.fork (.fork (leaf 30938365968) (.fork (leaf 32280543248) (leaf 33354285072))) (.fork (leaf 33891155984) (.fork (leaf 34293809168) (leaf 2236563))))) :=
  ⟨⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 37 1 (by decide)),⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩,⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 7 0 62 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433171) (.fork (leaf 2482323) (leaf 2531475))) (.fork (leaf 2547859) (.fork (leaf 2629779) (leaf 2744467)))) (.fork (.fork (leaf 2810003) (.fork (leaf 3022995) (leaf 3121299))) (.fork (leaf 3285139) (.fork (leaf 3350675) (leaf 3481747))))) :=
  ⟨⟨⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩,⟨(endpointC h 8 1 26 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 42 0 (by decide)),⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩,⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 3743891)))) (.fork (.fork (leaf 3842195) (.fork (leaf 3858579) (leaf 3940499))) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 2433059))))) :=
  ⟨⟨⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 41 1 (by decide)),⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2482211) (.fork (leaf 2531363) (leaf 2629667))) (.fork (leaf 3022883) (.fork (leaf 3121187) (leaf 3285155)))) (.fork (.fork (leaf 3350691) (.fork (leaf 3481763) (leaf 3596451))) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675))))) :=
  ⟨⟨⟨(endpointC h 16 0 22 0 (by decide)),⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 11 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940387) (leaf 3940515)) (.fork (leaf 4071587) (.fork (leaf 4136995) (leaf 4137123)))) (.fork (.fork (leaf 20335362088) (.fork (leaf 21543321640) (leaf 24764547112))) (.fork (leaf 25569853480) (.fork (leaf 26912030760) (leaf 30670127144))))) :=
  ⟨⟨⟨(endpointC h 16 0 47 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 0 59 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 22 0 (by decide)),⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 55 0 (by decide))⟩⟩,⟨(endpointC h 19 0 61 0 (by decide)),⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938562600) (.fork (leaf 32280739880) (leaf 33354481704))) (.fork (leaf 33891352616) (.fork (leaf 34294005800) (leaf 18322145326)))) (.fork (.fork (leaf 19932758062) (.fork (leaf 20738064430) (leaf 21543370798))) (.fork (leaf 22885548078) (.fork (leaf 24764596270) (leaf 25569902638))))) :=
  ⟨⟨⟨(endpointC h 19 0 37 1 (by decide)),⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩,⟨(endpointC h 19 0 59 1 (by decide)),⟨(endpointC h 19 0 62 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 19 0 (by decide)),⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩,⟨(endpointC h 22 0 41 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28522692654) (leaf 30670176302)) (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33354530862)))) (.fork (.fork (leaf 33891401774) (.fork (leaf 18322194484) (leaf 18859065396))) (.fork (leaf 19932807220) (.fork (leaf 21543419956) (leaf 24764645428))))) :=
  ⟨⟨⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 59 1 (by decide)),⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569951796) (.fork (leaf 26912129076) (leaf 28522741812))) (.fork (leaf 30133354548) (.fork (leaf 30670225460) (leaf 30938660916)))) (.fork (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 33891450932))) (.fork (leaf 34294104116) (.fork (leaf 18322210870) (leaf 19932823606))))) :=
  ⟨⟨⟨(endpointC h 25 0 61 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩,⟨(endpointC h 25 0 31 1 (by decide)),⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 47 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩,⟨(endpointC h 25 0 62 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335476790) (leaf 20738129974)) (.fork (leaf 21543436342) (.fork (leaf 22482960438) (leaf 23019831350)))) (.fork (.fork (leaf 24764661814) (.fork (leaf 25569968182) (leaf 26912145462))) (.fork (leaf 28522758198) (.fork (leaf 30670241846) (leaf 30938677302))))) :=
  ⟨⟨⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 25 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),⟨(endpointC h 26 0 38 0 (by decide)),(endpointC h 26 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 55 0 (by decide)),⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩,⟨(endpointC h 26 0 19 1 (by decide)),⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31072895030) (.fork (leaf 32280854582) (leaf 33354596406))) (.fork (leaf 33891467318) (.fork (leaf 18322292800) (leaf 19932905536)))) (.fork (.fork (leaf 20201340992) (.fork (leaf 20335558720) (leaf 20738211904))) (.fork (leaf 22483042368) (.fork (leaf 23019913280) (leaf 23959437376))))) :=
  ⟨⟨⟨(endpointC h 26 0 38 1 (by decide)),⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩,⟨(endpointC h 26 0 59 1 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 21 0 (by decide)),⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩⟩,⟨(endpointC h 31 0 38 0 (by decide)),⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 49 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764743744) (leaf 25570050112)) (.fork (leaf 26912227392) (.fork (leaf 27449098304) (leaf 27717533760)))) (.fork (.fork (leaf 28522840128) (.fork (leaf 28925493312) (leaf 30670323776))) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 31475630144))))) :=
  ⟨⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 13 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 19 1 (by decide)),⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩,⟨(endpointC h 31 0 37 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280936512) (.fork (leaf 33354678336) (leaf 33891549248))) (.fork (leaf 34294202432) (.fork (leaf 2236483) (leaf 2433091)))) (.fork (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699))) (.fork (leaf 3022915) (.fork (leaf 3121219) (leaf 3481795))))) :=
  ⟨⟨⟨(endpointC h 31 0 47 1 (by decide)),⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩⟩,⟨(endpointC h 31 0 62 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩,⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3793091)))) (.fork (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071619))) (.fork (leaf 4137027) (.fork (leaf 18322358344) (leaf 19932971080))))) :=
  ⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩,⟨(endpointC h 32 0 59 1 (by decide)),⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335624264) (.fork (leaf 20738277448) (leaf 21543583816))) (.fork (leaf 22483107912) (.fork (leaf 24764809288) (leaf 25570115656)))) (.fork (.fork (leaf 26912292936) (.fork (leaf 27449163848) (leaf 28522905672))) (.fork (leaf 28925558856) (.fork (leaf 29462429768) (leaf 30133518408))))) :=
  ⟨⟨⟨(endpointC h 35 0 22 0 (by decide)),⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩,⟨(endpointC h 35 0 38 0 (by decide)),⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 7 1 (by decide)),⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩⟩,⟨(endpointC h 35 0 22 1 (by decide)),⟨(endpointC h 35 0 26 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938824776) (leaf 32281002056)) (.fork (leaf 33354743880) (.fork (leaf 33891614792) (leaf 34294267976)))) (.fork (.fork (leaf 19933003852) (.fork (leaf 20335657036) (leaf 20738310220))) (.fork (leaf 20872527948) (.fork (leaf 21543616588) (leaf 24764842060))))) :=
  ⟨⟨⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 19 0 (by decide)),⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩⟩,⟨(endpointC h 37 0 26 0 (by decide)),⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25570148428) (.fork (leaf 26912325708) (leaf 27449196620))) (.fork (leaf 28522938444) (.fork (leaf 28925591628) (leaf 30133551180)))) (.fork (.fork (leaf 30670422092) (.fork (leaf 32281034828) (leaf 33354776652))) (.fork (leaf 33891647564) (.fork (leaf 34294300748) (leaf 19933020238))))) :=
  ⟨⟨⟨(endpointC h 37 0 61 0 (by decide)),⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 11 1 (by decide))⟩⟩,⟨(endpointC h 37 0 19 1 (by decide)),⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 35 1 (by decide)),⟨(endpointC h 37 0 47 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩,⟨(endpointC h 37 0 59 1 (by decide)),⟨(endpointC h 37 0 62 1 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543632974) (leaf 25570164814)) (.fork (leaf 28522954830) (.fork (leaf 30133567566) (leaf 30670438478)))) (.fork (.fork (leaf 30938873934) (.fork (leaf 32281051214) (leaf 33354793038))) (.fork (leaf 33891663950) (.fork (leaf 19933069396) (leaf 21543682132))))) :=
  ⟨⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩,⟨(endpointC h 38 0 59 1 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764907604) (.fork (leaf 25570213972) (leaf 26912391252))) (.fork (leaf 30133616724) (.fork (leaf 32281100372) (leaf 33354842196)))) (.fork (.fork (leaf 33891713108) (.fork (leaf 21543698518) (leaf 26912407638))) (.fork (leaf 30938939478) (.fork (leaf 33354858582) (leaf 18322686064))))) :=
  ⟨⟨⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 61 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 59 1 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩,⟨(endpointC h 42 0 37 1 (by decide)),⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859556976) (leaf 19933298800)) (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 21543911536)))) (.fork (.fork (leaf 22483435632) (.fork (leaf 22886088816) (leaf 23020306544))) (.fork (leaf 25570443376) (.fork (leaf 26912620656) (leaf 27449491568))))) :=
  ⟨⟨⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩,⟨(endpointC h 55 0 22 0 (by decide)),⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 38 0 (by decide)),⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩⟩,⟨(endpointC h 55 0 61 0 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27717927024) (.fork (leaf 28523233392) (leaf 29462757488))) (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 30939152496)))) (.fork (.fork (leaf 31476023408) (.fork (leaf 32281329776) (leaf 33891942512))) (.fork (leaf 34294595696) (.fork (leaf 18322751608) (leaf 19128057976))))) :=
  ⟨⟨⟨(endpointC h 55 0 13 1 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 26 1 (by decide))⟩⟩,⟨(endpointC h 55 0 31 1 (by decide)),⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 41 1 (by decide)),⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩⟩,⟨(endpointC h 55 0 62 1 (by decide)),⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 13 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933364344) (leaf 20201799800)) (.fork (leaf 20336017528) (.fork (leaf 20738670712) (leaf 21543977080)))) (.fork (.fork (leaf 22483501176) (.fork (leaf 22886154360) (leaf 23020372088))) (.fork (leaf 24765202552) (.fork (leaf 25570508920) (leaf 26912686200))))) :=
  ⟨⟨⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 21 0 (by decide))⟩,⟨(endpointC h 59 0 22 0 (by decide)),⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 38 0 (by decide)),⟨(endpointC h 59 0 41 0 (by decide)),(endpointC h 59 0 42 0 (by decide))⟩⟩,⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 61 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449557112) (.fork (leaf 27717992568) (leaf 28523298936))) (.fork (leaf 28925952120) (.fork (leaf 29328605304) (leaf 29462823032)))) (.fork (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 30939218040))) (.fork (leaf 31073435768) (.fork (leaf 32281395320) (leaf 33355137144))))) :=
  ⟨⟨⟨(endpointC h 59 0 11 1 (by decide)),⟨(endpointC h 59 0 13 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩,⟨(endpointC h 59 0 22 1 (by decide)),⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 31 1 (by decide)),⟨(endpointC h 59 0 35 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩⟩,⟨(endpointC h 59 0 38 1 (by decide)),⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 643768717489364360317315907589)) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 21441080778755)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 648721082183211673325238550535) (leaf 4260103))) (.fork (leaf 4309255) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 9346855575561) (.fork (leaf 18143082831881) (leaf 44532435656719))) (.fork (leaf 79716807745551) (.fork (leaf 18143082815497) (leaf 44532435656717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 79716807745545)) (.fork (leaf 79720029102097) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4342033) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533))) (.fork (leaf 4325653) (.fork (leaf 47832447000599) (leaf 688339998553290462583100424198)))))) (.fork (.fork (.fork (.fork (leaf 4325655) (leaf 84114317434889)) (.fork (leaf 84116464934935) (.fork (leaf 84114854322197) (leaf 84114317418505)))) (.fork (.fork (leaf 84116464934933) (.fork (leaf 84114854322185) (leaf 84118612484121))) (.fork (leaf 84118612418569) (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329))))) (.fork (.fork (.fork (leaf 4260121) (.fork (leaf 85214231765019) (leaf 85216110813211))) (.fork (leaf 85216110829595) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524)) (.fork (leaf 34636831121435) (.fork (leaf 34636696870935) (leaf 34636696870927)))) (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 34638307647527)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 31338833174565))) (.fork (leaf 57727112241189) (.fork (leaf 31338833174537) (leaf 57727112241161))))) (.fork (.fork (.fork (leaf 57728185999397) (.fork (leaf 57727112224777) (leaf 57728185999369))) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4358443))) (.fork (leaf 4374827) (.fork (leaf 95111044505643) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071037453)))))) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4358445) (leaf 61026049810471)))) (.fork (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 34637770711055))) (.fork (leaf 61027123585063) (.fork (leaf 61027123585039) (leaf 96214717030447))))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4358447))) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (leaf 63225610018867) (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453)))) (.fork (.fork (leaf 4374837) (.fork (leaf 34638307680295) (leaf 65425170161715))) (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 100609005346855)))))) (.fork (.fork (.fork (.fork (leaf 100609542250535) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 35738356228151) (leaf 4210999)))) (.fork (.fork (leaf 4358455) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (leaf 31339772813337) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 31339772715033) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 772530199529254877038446444568)))) (.fork (.fork (leaf 772530199529286403885239795736) (.fork (leaf 4227385) (leaf 4325689))) (.fork (leaf 34638576115739) (.fork (leaf 34638576050203) (leaf 67624193450011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638307647519))) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 4260159) (leaf 4358463)))) (.fork (.fork (leaf 35738356260897) (.fork (leaf 35738356228129) (leaf 70922862583865))) (.fork (leaf 35738222010401) (.fork (leaf 70922862534689) (leaf 792339658304644127970357018656)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 802244386511778662864833232900) (leaf 802244385921482852506127581188))) (.fork (leaf 4227397) (.fork (leaf 56630687948871) (leaf 47834057990151)))) (.fork (.fork (leaf 817101480593356629586108497930) (.fork (leaf 4309323) (leaf 4391243))) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209390692394298373619726)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62128917192721)))) (.fork (.fork (leaf 831958574084535202057401466896) (.fork (leaf 831958574674898568059919368264) (leaf 4342097))) (.fork (leaf 4391249) (.fork (leaf 50033618231379) (leaf 48934106603603))))) (.fork (.fork (.fork (leaf 48933972254741) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 68727329235029)))) (.fork (.fork (leaf 846815668756404478286534066198) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815668756404478836625522758) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 67626206978075)) (.fork (leaf 52232909905947) (.fork (leaf 50033349713947) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 68725718605909) (leaf 68725718556701))) (.fork (leaf 861672761804897222335639683100) (.fork (leaf 4391261) (leaf 52232909938767))))) (.fork (.fork (.fork (leaf 52232641437727) (.fork (leaf 866625127531766708720460480542) (leaf 4391263))) (.fork (leaf 4366867) (.fork (leaf 124801482793059) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 61029942616163)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 891386950410734484999132217384) (leaf 891386950410734484999266435112))) (.fork (leaf 891386950410702958152473182248) (.fork (leaf 4260201) (leaf 4276585))))) (.fork (.fork (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 62129722712109)))) (.fork (.fork (leaf 68726792478765) (.fork (leaf 68727060930605) (leaf 68726792429613))) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 62129856700463) (.fork (leaf 70926084202601) (leaf 62129722695761)))) (.fork (.fork (leaf 70926084153425) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 67627817787491))) (.fork (leaf 67627683438675) (.fork (leaf 68727329415253) (leaf 68727329415221)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 926053502972490749277473914934) (leaf 4325751)))) (.fork (.fork (leaf 4301323) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 68727732068443))))) (.fork (.fork (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595)))) (.fork (.fork (leaf 137997098901563) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989)))))) (.fork (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4391293) (.fork (leaf 69827243663423) (leaf 4235779)))) (.fork (.fork (leaf 70927023841345) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 70926889394241) (.fork (leaf 950815326183454877938036244544) (leaf 4358529))))) (.fork (.fork (.fork (leaf 74225961426947) (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4473221) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4505991)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))) (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 970605443289473469417939566600))))) (.fork (.fork (.fork (leaf 88520954880137) (.fork (leaf 101716168220809) (leaf 4456841))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 96216999387271)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4505999) (.fork (leaf 4538767) (leaf 4571535))) (.fork (leaf 114908697059465) (.fork (leaf 114909770817673) (leaf 88520417943569)))) (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4522389))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)) (.fork (leaf 101717107744919) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4522391) (.fork (leaf 88520954929301) (leaf 88520954929289))) (.fork (leaf 119307817394327) (.fork (leaf 88520954912905) (leaf 88520954912793))))) (.fork (.fork (.fork (leaf 101715631349897) (.fork (leaf 88520954814489) (leaf 119309428072601))) (.fork (leaf 101715631349785) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 1010224360840251973481320841352) (leaf 106115288539289)))))) (.fork (.fork (.fork (.fork (leaf 123709622067353) (leaf 4424089)) (.fork (leaf 4473241) (.fork (leaf 4538777) (leaf 4571545)))) (.fork (.fork (leaf 87421711769627) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4571547) (.fork (leaf 1020129090227928585098253926428) (leaf 105014166282395))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766))) (.fork (leaf 4489631) (.fork (leaf 123705863954585) (leaf 123705863954577))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 1044890913106887354177939357734)))))) (.fork (.fork (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902)) (.fork (leaf 101717107876007) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4555175) (.fork (leaf 4571559) (leaf 97318121824393))) (.fork (leaf 128104447402121) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 136904835539113) (leaf 4424105)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))) (.fork (.fork (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (leaf 130303738880045) (.fork (leaf 105015105871919) (leaf 131403384938639)))) (.fork (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 102816619585587))) (.fork (leaf 133602945163315) (.fork (leaf 101717107974323) (leaf 99517816021045)))) (.fork (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (.fork (leaf 4440501) (leaf 100617327796375)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 135801968320567) (leaf 1084509830362486425114991837238))) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735))) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241)))))) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 101716973658265) (leaf 136901614280873)))) (.fork (.fork (leaf 136901614280857) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 105016045559963))))) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 106115557187757) (leaf 103916399665325))) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 103915996946589)))) (.fork (.fork (leaf 139100905971885) (.fork (leaf 140200686117051) (leaf 106115691372719))) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 140200686117023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551866551) (leaf 140200551866543)) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223)))) (.fork (.fork (leaf 141304358510783) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))) (.fork (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 114912724066501)))) (.fork (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (leaf 119311441666247) (.fork (leaf 4407751) (leaf 4473287)))) (.fork (.fork (leaf 4587975) (.fork (leaf 128106595147973) (leaf 1129071441495734758279226654792))) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (.fork (leaf 136904835801289) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 4407755) (leaf 4489675))) (.fork (leaf 4506059) (.fork (leaf 4538827) (leaf 4587979)))) (.fork (.fork (leaf 121509793849541) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (.fork (leaf 4587981) (leaf 122609439695047))) (.fork (leaf 113813078204559) (.fork (leaf 122609439694991) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558))) (.fork (leaf 123710025113807) (.fork (leaf 4407759) (leaf 4506063)))) (.fork (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 132505178595533))) (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 132505178595529))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 1148880899717676649354309533776))) (.fork (leaf 4587985) (.fork (leaf 1153833264669805403740172337234) (leaf 4587987)))) (.fork (.fork (leaf 134705007206597) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660))) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 122609976533143) (leaf 1163737994057491022557568221270)))))) (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 122610379350171))) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 122610245001371)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 123709890977997))) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 123710025195727)) (.fork (leaf 140202833862875) (.fork (leaf 140202833862871) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699612367))) (.fork (leaf 141304358772959) (.fork (leaf 123710025212065) (leaf 1188499817268446144018875940960))))) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))))) (.fork (.fork (.fork (.fork (leaf 129207986053219) (leaf 133606166782051)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 133606435217507)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 134706081079523))) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 136904835670185) (.fork (leaf 1208304440598833875863278518376) (leaf 141303956250857)))) (.fork (.fork (leaf 4473321) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (leaf 140203773485263) (.fork (leaf 140203773452495) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 141304358904047) (.fork (leaf 132507192074417) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005152948451)))) (.fork (.fork (leaf 134706483716275) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (.fork (leaf 1238016210652010589123188785268) (leaf 1238016210762704572061983604852))) (.fork (leaf 4424181) (.fork (leaf 4473333) (leaf 140204444672243)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 140204310421687) (.fork (leaf 140204310323383) (leaf 141304358969591)))))) (.fork (.fork (.fork (.fork (leaf 136905775554793) (leaf 136905641238745)) (.fork (leaf 141303956185273) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204713140467)))) (.fork (.fork (leaf 140204713140459) (.fork (leaf 140204713140443) (leaf 140204713140411))) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578693311) (.fork (leaf 140204310388959) (leaf 140204310388927))))) (.fork (.fork (.fork (leaf 140204310257855) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678))) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 4489727)))) (.fork (.fork (leaf 4522495) (.fork (leaf 141304359002337) (leaf 141304358969585))) (.fork (leaf 141304358969569) (.fork (leaf 141304358969537) (leaf 141304358904033)))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224751841) (.fork (leaf 141303956250849) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1089541))) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))))) (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))) (.fork (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489))) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209))) (.fork (leaf 1728595) (.fork (leaf 1794139) (leaf 1810525))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771))) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 84122370514961) (.fork (leaf 99515533533201) (leaf 100615045177361)))) (.fork (.fork (leaf 137998441078801) (.fork (leaf 96217535471641) (leaf 99516070404121))) (.fork (leaf 100615582048281) (.fork (leaf 137998977949721) (leaf 138000454344751))))) (.fork (.fork (.fork (leaf 100617461096501) (.fork (leaf 138000856997941) (leaf 9663807499))) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 12214951990))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (.fork (leaf 9866182672) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336)))))) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 1204259) (leaf 11275493416)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16644202616)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12214255651) (leaf 12215148598)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 13825761358) (leaf 14227767331))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 105564391079976) (leaf 109962437656616)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 98967723868206)))))) (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))) (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 12080144436))) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 13087719478))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 12885450816))) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 112163071557696))))) (.fork (.fork (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))))) (.fork (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 113263388508236))))) (.fork (.fork (.fork (leaf 131955086458956) (.fork (leaf 136353133035596) (leaf 116562057658446))) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 131955623329876)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 131955757547606) (leaf 136353804124246))) (.fork (leaf 136355548954736) (.fork (leaf 2236427) (leaf 2433035)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2465803) (leaf 2482187)) (.fork (leaf 2482315) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (leaf 2629771) (.fork (leaf 3022859) (leaf 3121163))) (.fork (leaf 3121291) (.fork (leaf 3285131) (leaf 3350667))))) (.fork (.fork (.fork (leaf 3481739) (.fork (leaf 3678347) (leaf 3776523))) (.fork (leaf 3776651) (.fork (leaf 3793035) (leaf 3940363)))) (.fork (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4136971))) (.fork (leaf 4137099) (.fork (leaf 19932512272) (leaf 21543125008)))))) (.fork (.fork (.fork (.fork (leaf 24764350480) (leaf 25569656848)) (.fork (leaf 28522446864) (.fork (leaf 30133059600) (leaf 30669930512)))) (.fork (.fork (leaf 30938365968) (.fork (leaf 32280543248) (leaf 33354285072))) (.fork (leaf 33891155984) (.fork (leaf 34293809168) (leaf 2236563))))) (.fork (.fork (.fork (leaf 2433171) (.fork (leaf 2482323) (leaf 2531475))) (.fork (leaf 2547859) (.fork (leaf 2629779) (leaf 2744467)))) (.fork (.fork (leaf 2810003) (.fork (leaf 3022995) (leaf 3121299))) (.fork (leaf 3285139) (.fork (leaf 3350675) (leaf 3481747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 3743891)))) (.fork (.fork (leaf 3842195) (.fork (leaf 3858579) (leaf 3940499))) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 2433059))))) (.fork (.fork (.fork (leaf 2482211) (.fork (leaf 2531363) (leaf 2629667))) (.fork (leaf 3022883) (.fork (leaf 3121187) (leaf 3285155)))) (.fork (.fork (leaf 3350691) (.fork (leaf 3481763) (leaf 3596451))) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675)))))) (.fork (.fork (.fork (.fork (leaf 3940387) (leaf 3940515)) (.fork (leaf 4071587) (.fork (leaf 4136995) (leaf 4137123)))) (.fork (.fork (leaf 20335362088) (.fork (leaf 21543321640) (leaf 24764547112))) (.fork (leaf 25569853480) (.fork (leaf 26912030760) (leaf 30670127144))))) (.fork (.fork (.fork (leaf 30938562600) (.fork (leaf 32280739880) (leaf 33354481704))) (.fork (leaf 33891352616) (.fork (leaf 34294005800) (leaf 18322145326)))) (.fork (.fork (leaf 19932758062) (.fork (leaf 20738064430) (leaf 21543370798))) (.fork (leaf 22885548078) (.fork (leaf 24764596270) (leaf 25569902638))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 28522692654) (leaf 30670176302)) (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33354530862)))) (.fork (.fork (leaf 33891401774) (.fork (leaf 18322194484) (leaf 18859065396))) (.fork (leaf 19932807220) (.fork (leaf 21543419956) (leaf 24764645428))))) (.fork (.fork (.fork (leaf 25569951796) (.fork (leaf 26912129076) (leaf 28522741812))) (.fork (leaf 30133354548) (.fork (leaf 30670225460) (leaf 30938660916)))) (.fork (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 33891450932))) (.fork (leaf 34294104116) (.fork (leaf 18322210870) (leaf 19932823606)))))) (.fork (.fork (.fork (.fork (leaf 20335476790) (leaf 20738129974)) (.fork (leaf 21543436342) (.fork (leaf 22482960438) (leaf 23019831350)))) (.fork (.fork (leaf 24764661814) (.fork (leaf 25569968182) (leaf 26912145462))) (.fork (leaf 28522758198) (.fork (leaf 30670241846) (leaf 30938677302))))) (.fork (.fork (.fork (leaf 31072895030) (.fork (leaf 32280854582) (leaf 33354596406))) (.fork (leaf 33891467318) (.fork (leaf 18322292800) (leaf 19932905536)))) (.fork (.fork (leaf 20201340992) (.fork (leaf 20335558720) (leaf 20738211904))) (.fork (leaf 22483042368) (.fork (leaf 23019913280) (leaf 23959437376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764743744) (leaf 25570050112)) (.fork (leaf 26912227392) (.fork (leaf 27449098304) (leaf 27717533760)))) (.fork (.fork (leaf 28522840128) (.fork (leaf 28925493312) (leaf 30670323776))) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 31475630144))))) (.fork (.fork (.fork (leaf 32280936512) (.fork (leaf 33354678336) (leaf 33891549248))) (.fork (leaf 34294202432) (.fork (leaf 2236483) (leaf 2433091)))) (.fork (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699))) (.fork (leaf 3022915) (.fork (leaf 3121219) (leaf 3481795)))))) (.fork (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3793091)))) (.fork (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071619))) (.fork (leaf 4137027) (.fork (leaf 18322358344) (leaf 19932971080))))) (.fork (.fork (.fork (leaf 20335624264) (.fork (leaf 20738277448) (leaf 21543583816))) (.fork (leaf 22483107912) (.fork (leaf 24764809288) (leaf 25570115656)))) (.fork (.fork (leaf 26912292936) (.fork (leaf 27449163848) (leaf 28522905672))) (.fork (leaf 28925558856) (.fork (leaf 29462429768) (leaf 30133518408)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30938824776) (leaf 32281002056)) (.fork (leaf 33354743880) (.fork (leaf 33891614792) (leaf 34294267976)))) (.fork (.fork (leaf 19933003852) (.fork (leaf 20335657036) (leaf 20738310220))) (.fork (leaf 20872527948) (.fork (leaf 21543616588) (leaf 24764842060))))) (.fork (.fork (.fork (leaf 25570148428) (.fork (leaf 26912325708) (leaf 27449196620))) (.fork (leaf 28522938444) (.fork (leaf 28925591628) (leaf 30133551180)))) (.fork (.fork (leaf 30670422092) (.fork (leaf 32281034828) (leaf 33354776652))) (.fork (leaf 33891647564) (.fork (leaf 34294300748) (leaf 19933020238)))))) (.fork (.fork (.fork (.fork (leaf 21543632974) (leaf 25570164814)) (.fork (leaf 28522954830) (.fork (leaf 30133567566) (leaf 30670438478)))) (.fork (.fork (leaf 30938873934) (.fork (leaf 32281051214) (leaf 33354793038))) (.fork (leaf 33891663950) (.fork (leaf 19933069396) (leaf 21543682132))))) (.fork (.fork (.fork (leaf 24764907604) (.fork (leaf 25570213972) (leaf 26912391252))) (.fork (leaf 30133616724) (.fork (leaf 32281100372) (leaf 33354842196)))) (.fork (.fork (leaf 33891713108) (.fork (leaf 21543698518) (leaf 26912407638))) (.fork (leaf 30938939478) (.fork (leaf 33354858582) (leaf 18322686064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18859556976) (leaf 19933298800)) (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 21543911536)))) (.fork (.fork (leaf 22483435632) (.fork (leaf 22886088816) (leaf 23020306544))) (.fork (leaf 25570443376) (.fork (leaf 26912620656) (leaf 27449491568))))) (.fork (.fork (.fork (leaf 27717927024) (.fork (leaf 28523233392) (leaf 29462757488))) (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 30939152496)))) (.fork (.fork (leaf 31476023408) (.fork (leaf 32281329776) (leaf 33891942512))) (.fork (leaf 34294595696) (.fork (leaf 18322751608) (leaf 19128057976)))))) (.fork (.fork (.fork (.fork (leaf 19933364344) (leaf 20201799800)) (.fork (leaf 20336017528) (.fork (leaf 20738670712) (leaf 21543977080)))) (.fork (.fork (leaf 22483501176) (.fork (leaf 22886154360) (leaf 23020372088))) (.fork (leaf 24765202552) (.fork (leaf 25570508920) (leaf 26912686200))))) (.fork (.fork (.fork (leaf 27449557112) (.fork (leaf 27717992568) (leaf 28523298936))) (.fork (leaf 28925952120) (.fork (leaf 29328605304) (leaf 29462823032)))) (.fork (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 30939218040))) (.fork (leaf 31073435768) (.fork (leaf 32281395320) (leaf 33355137144))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348547,290172304045878823540396036,29856974738307892275596510602104838,329669314667782341886561420658827857927,1862084285640941804983915515915,2436488464164506157716462047251,20690524044323148489539790337413150,149555675439302476629079998582422769698,20771693305280312827445610525757478,200727545010089187232405967261389066281,2535586541190792238241093783602,19554312888324648241630495588716604,305741587804228498985678562294759821373,43974660955555465882030788471492670,204715715923834479875035254791665913922,2228539930171862519384753442890,2795589178279578608743152335584827031729545696354209435726,43567507215594198805125342282715216,38944762041267400733681391961641043,42512821916204311943080085215842388,30402882453412891824213,180786690887057399296261342489443831895,206045106109574001498458168018311352408,4536095224758256227553485590617,32886730854116157514563312765433374896712696565853,29856974738307891843248747082846305,25151990491887668129870123727786083,311059879278437808195661973974506147949,265862476152207873676006382408867254382,20771524945437478772865064742686847,334986226591506927531424742891830644864,763336833155820263848641267805240620523812351278223534,43567269502090665129625028923592881,419648861982314324623506379782940845356029897858763382847003463864,20771653696034759424101890259423418,252573765581478272060221599536183152828,90989405557690953151704014424374834769361488842960,419654085904181934782661867906258078274446017378611475627799646439,20771485298711682736296312020930794,28162158444373310973605681226720927495566374128402463515206752557807571193,17525824332698954829484502415053052,196739373710084838569004015051107209469,4753999269073820604872522731774,3169205089899514502266808701183,139864740096,271180767299607057586199107654264819970,145237709059,15578673284223310095370411769336069,110339657991,3644650234838908657026756776200,297766625527204496884829708158133866762,281815159004971260743622292214492958988,3644650234838908665822849798413,319035490701483669729178003869753413902,24989711405599679413259709092335888,147387617553,42269670743487100654289191162679572,29856974738307892383682901658997013,2308629782568823610469485178274284269998358,2951377208353343733151826252055,149531234584,129667010841,139865002266,149533528347,20122051957483014270628282619662621,129667797280,146311647521,281811264772426257750606996552715342115,27304225998921011302694,3644632100508856551023087980839,24990355211791360266338923818127656,11419370043260716514491187004447441428989088045,1484759985806680735895459857299617038740705919328588079,26854801702185222375792807223038257,28337441763843861025075,34388352219162156208437,35537218114064400260445069748408630,162180745131974368052331511499049046331,40648345780556591932503439260586301,329669314667782341886561352488838500670,2700651025758472944737219356782598322393407,281815159004974887521045144715237003584,3169281252668872079474821173569,29143279556739932595507027048004635709229881920230411103123630057286363183552830902598,157527554463181638037748250011839009098,6253255329904168500848802943595689529508531178801841606990,289791906223162394432705172794662064463,20202993461656632660168403024515414,20771574467875786934626448950464856,25962752021863400093072131648688474,25962752021863400093065534578921819,25962752094399687139706233443357020,2525698731155825208326818042210,19229546761166655046053559698624869,168167544569223673920842429370067947878,1644360053834124851057981014944967000494439,196739374185455023761037313553412002153,24016036828635119678110564402598251,265862232723678546680097515606527971692,265862232723678548598829126245079847277,33208048793643770974574,14929606600550300934881348075032944,763345604306798908572740868748690356730303106910687639,18255703873922563385206890509406622,20690523994748187730081633210667456,419653683581048900653429056878573772986293736454397569446290952663,111667078940856538002387589058337444317,25962128087993308903481781278216672,763345601764132819747470106521742437213829235718754800,419653683581069854203206307753883885239916247656753016750298534396,112546911607397776044286712184767738778019303297533,212692058048464534694337067122217193983]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 123230196173777965505501001352344261229885880102973459062870559083298015318549686699538020192889046208083305264095510390423195524996640796823064085716664790505990251333630325836866266077592380876888025503837012974154656591056415619773420970801635436121493100067343323834970312952305477216534154809236278231723536633381695830358109020783491334519225720366145582014599435014551261650146595022409400328160131365739328405811048805627514542382560928503688691012970659862000192515243985315822714673391424086013526681280464443722291270088134837024882492589356570292664260613468861443042819091841199043112591409105936979777528971679739633323126458093350068343339836454478381757519965939302893313363684546610416786740806621758000595704944464167417346725554076771718301391794027946857797198094751194363173241519168043908998743235016592669541038804954005680268186617923831612498765724774931907616241875313732613662148712410373555770885054491584088553290178536374015941374495525229917281811772831590876270055195264488843611449811985758818090720281932891900101398649161495184060277506396011427741873162638333246208343975685345474559452514832446356819609562150403081245748283545465360971908534543821014325052717206017384845902507249696660193991769327636438676439974861403841936226498702163482727286493246011973814959595379389914909546569728532066418457095570806919314120494448025608576690149801689971394288022013193777514326132124042520363891241628689411330219892450485300079829333489899854854100320948761357173189655829775608078478964763641383025666895789445083764087209040981116817384069363289925644390700878738747617330313143838479455989910143517070049796951825082138935044002953699901353612766883933774744778639362190926416296105706220778097686829948752179189782783491742128001973641118882316209431073691915467842163632024386219503980296015190713565954394168863619076377439745859490469010630891777440474348695064514610841500581597440301560747055105277707720967272259053997362122796969199855466891242760850128662402596709178014960040187560947912143449342305206171244788738460338540540062819442343093675802432743895407660607117059569068302918731500650965574121150013992708944375397375307753157016435010435871581796074707582255408591787874349852903635737793541006102156348778111077579446753200669852685636046176404160895185603764165263523627259858844342132039099947946406758137898459045905347677020397815359703607374951062555470411151640302676356353268832349269443001362719874655550428496773925090985048825462871255808909214095970316590540928095079001003855140810493488180775756184230994710825829131651653456419643892479831623805952815595559729481086720784579465023840978943710579722620158529728125599764635754603796961311019571646777215022865666542860959375781701897300350806646864385007690558331527742655893231554670836526873259336695613519231468043645864863172550505851461780077023277018061191189254157095275372777313635169782836063522466674824632197464027373320340008843268625906590302893248699986867226723282738922938119473089283755973880850126573473281665312149849649549131998922458092030572543892962373172727973588174506314719580533798596900504141243604243814589078632834157242718549054982895029377930364964139936178301941765511376799219087863189146)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [763336832442196408190903038064391727763052233531757083,334986226650931676194581820187061522993,230707052368208281332468741591783744977516015879838822932161823336975274611299,329669314608361220000863099292069925476,186098978530297227665319754176544379545,329669314667782341296265542130132849314,3169205088866370713557492830900,230705175093183850936527662606863216162913162970161479919439520852624978481856,3451292827682102442888898629108735947835583330717699092712222926869302,20690523976614300435862195590075194,34401264525765547754731697400451900,419654085315547986202738323964792144077926956439586638591871980349,20690523991123033728866622828647232,165508114913033589042080036710906237766,27748545081565064998358810310153100,3437806266904969102972832349919579903148453148788438069720055040709622,209004190203027195483829063202642501465242642108880671530757198839,34387379333888355865594,829410632724855229371663390137138519920313335696965114347525116927]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5109332074861547559095053914270521281924601058017225227872695636531418294729109718959441046499289507416958170281703962702002218304957803695252884743673545490726160929264615946178727955244800088718779474625710464116356698055252932497636958530626490003968140205178947659407279452846525094074891079937104780686372165641287633260178756510390533948382000335495668892741912756034130872784918746610411581938821405625579237498095722400603242554132151024684599062451263487042720336130014601548777536104867039957141101327925284788058762697013512986387640003857595371750353939169826455479523400702880384079154176524588610221385759369297791697813765950808043627169238576079777750900280895642206643467666206384298375030810026536688037804756217200409990962868308260823477516341047742390184469137180428607065162284422104260629671093596299283199365787818531523199029691623892234801482520498570135055427403377406271005107804680664205295465855514814673605511037894893989965870686791826828093002742200656117947453466341682321600622736268022928590604295189913499443419573870819040409792621198537452537996350785652142756405082833281049642663492488800355393420821509536672451717774669179425120633572407571153131816367715205855878674832339970251211729070126049922488784012100400341396384109571938614051370167239918700508963603617304555667379855662157932325328882312625374178705354935260159989228665581772586890833243182664812209391588219932316374400786629452518088350307542609691692160263198781305555321216865159826521700178268511071435170728237709296561497137795713397326282886596054501446429720640272874008118785443510740765169831179292562913398944689991074984029314899613545876722605867293204798882368390054469923554628727299565999484050181427675927258371027510580060852477361284305634824834532328435315503883520402580401593615169374361279561913565658789176089933490683893030913101412746695666430497490342621418095090033216607642447067877112816059346481634060371479845260553702931694434798434701272599858754738183809786478164675424484161375355867109249100296960297482356282517431184616809670519403060587010471967240751007075133068022716497456737025927381635891965178648311605096159536113652265169537396083931650527443143453591275996500274022588235399476961657152665982131471511020930692300780932065236744589148619445969161312316993872979486237747980968037160112377116122618668748249632236905793092012386956762873787977876724494349386782120765725610047916587779886046021882729794219006847911986237560675927243929825965930659794764675205667468628263721113435094924610980964135780768096567333487880653035161976984500329007782166438231249243295032423625960830173077471191486347155071773811336540565314488970689349665719522643046469482715128394366145032114668886969762752906148815491292005156459185992543357884744138955796210293675751271601529247391612209515743300569073)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1889953982251608247956322728882612799411585778089829975321271591160585534228927677,43162096766047774152942870219265214,149553078914501959391366305154811565252,3644784425604849852068130198815,24989711368122979023220606944548176,419654085315547986202738323964792144077926956439496584192852759923,126832664939085283285879393526278881568693715657944340279833997309166395716169204880709067,24990355211791360284353322327610848,1039013191180986640679470009918780592616905412214420897616748415936835128410192314059048162815]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 218730980270772936464244346984714630764212870338077545340811698602925725458224114453749465962121858148505059764794557609771851935165634742636711548585856931832749539400930589546098509175738720565958433210268021247877892461765620322604078884034565079541947317168422179496237477845959068648859613084958577305522344638229892122565011564632535889734087743056553292303781286006937594455500105005384861362322667436530415079108830710544668472085135858420846551763417594836147947572420788228417018516248748795371282727741783634222546181888594838570027631709469280192731490290849258997010447494901208916508222691814027054414240548565475504273883410949584696881341187051766009334355348298881017600553551590607036627225140812441545324491870556766223123977420855094856571669929447211474338532214849942636758609154526464729371983505148548689726496184191888089151125007641066417066487884565870154045957082022449017551327776115008219681604049556169033736026182144223158620028829372941607093233221098473405034510424096564422018897826596438934688473249872054068829942330118216055879719166312897899466541115999407280009278501646121478448625485096048941512953126567874247049958377048444884698043770700709620825082139955755224551277371254945765885027036176187852686307940371162856569788425549637179007944315131319953739906644190539880546383791561886928122766367008689775486994545399864713823932142398913846332677164414820800508022709534965619092424405511285606795902352311629769208683560070971526336086103787491162884494377769879975302519496391265279775322523634945242942093593832063619929121339385653588669754957938483717636731539496830555328238676124061919125539311725473441462459107554368042486939757395357737697918144254073456024785591280815065940704005440796555069541414631941183168218038662654300045727524700767015721877900277445906084695656026969192021610570911909455401221257275811150152284413045949338799650207638769340735519246429067267305874201052278655673916315553540926048768562371104816705381637245572368468570352924508067182187800218233993638837179114818760059328947823576636899059372964640629238539365421584191131415527476154584272388685410313608732904451049400229291681815836106396046370356719982396118490438004969982640460932511798570583162647703763073942902539807929527068246641349293731609914597141295815509747719151366338054933997575982971274890556072163098141250953040562246304636739447750800958971459222804459635967080151925026362624547658794431935465558426601752952644840212697459788388780486425351870930733140504073822850155313873064798586451622377193645739902668259769253683006156930871925043529875697302797634647112094214903584463645490570044520419520522893920742698718683799434093578968620229465609675300377163825938844335260496612213796599714096103906065822512193355928)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2308641084901010426155525582032168899843586,43242750948432238402841872903018084,40242836255903469238386607995000714,3208861485626584720714412201867,4199373111202938668743448074124,34401432955729768821830085427599246,1646051901543025974579760653022505798921222637404997839007195387493838904448123502702075910031,1654200045448363920734306685995597172214571463053770273440481017583882389118123980680510117776,203918009431035133428149261710839611998080284857602739796288886836559914337343259428853649,191982251757200251365974232833250132391517620499669567949564034300833842485516422882072466,1898644362608628242834468996119081558166647092424461773457469618646530908534232831378162522003,38944762048520955705412363075196820,289791500574972739693747890257252718485,38944762048520955705410162441328536,38332820838172078710612571573663480104279525228768152147403030364468743305358878018389855636610438905808932116378,265862475835286759219624245176182511517,329669314667782341886507307093751011232,265862232723678548598829143839681812386,32454242362093741088905258800256933,2911758290802637286683556648870,571203542324484567502328329885949227640489735563744486733374005716269172441048434221445934779015411341224,38944752137747086612768778280245162,148459853739,37321971159045143031472553543997357,36348465030176330186136438178846639,69726994843389625003467678440819068720275984157361173525241591826295277261740008634654517054172370865,38944752137747086360565000124241842,305741587853746100557093773290724792243,2504627776457083889428273678758212391049143,40891863459700451058728490971699129,27586176758401615272575240493471675,38944762046103104066176506045405117,149533595582,36348603640774365979220955191318464,244597423605431251003163465779297949634,7405832655303098032860190200639126858159774909499028281284,904032306555553959086944797447808493758212629883983815,41657524977320113908159717963498964063937754142667,42594189297145527381072347183257549,24015016763624158979734246875469776,1436882652777240755006518861403308739207581226020247507,1377018814961397306686435673510585542567921425727231958,4575714140242945341170752362455,4912455596463820795857493039064,38944762012252738377101318684678105,1644360048722908113336188652890461175060442,329669314529129430118844100839923423196,212692057454238801643915383324452231134,277024525183273767174544597266356496048695622286016027631883374349564116474659630098225119,44542568424457712653901311507503073,196739374274643526250824648695112407012,41945152189828673927506035142105061,2733473160643470340087429076966,204715715923870748239973569215937517544,30830976061325863755319075577108459,2693952182760441666778899552241,3268289863133308068728265840626,1137509385371621685994188157317080332076561649256306676,4912454387537965143628763895799,4199313873395037688543783950330,200727545010060170946699873308924909563,273045939291995474037301539281181929327891973079637245892359662534418840498559363093960701,3941850149484205748954369038334,291121621541477460303176509243195594751]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 6604294773094500642156759687201523302383270292734079367676314443829736889555210387130150158485636612381591484442694122080407333095145159389181849474776376323682916273317506420259608690624775786592025238710507519327099531250857440894590195348463496636695977750948778035663621852654325132267641151384796249493215591073700967884100683177785938459872932010860515945558640633975989039557228216455140876865938747748201000306065307124499619093780569278378929548742406333302683101791935046053799387138802761125500603092330842729799395284854777162806623350833789634317530676521963731962088617618542345507750600351483437733297937080019669667348431503367316101942335479811501485251368139887526292126429159183870033744267688428613102396417317689229526769314209304218370148378722752718185829612310508295226930109959608988664147518153741976324333534215037833567965935039819699495524323818816336956659516911506938008383912864241106735931313188833865630501648917617150993593871965697741872412547991282072085194920246893375101933252785225063271891975281423921267349670401207769592629611946993198514172148239628026181782134569967739022612329175773492668227181897722643782228035978062441716478767297545952610966220513567335588315583012969204903982387375874479101872315639185453805027954141663372823995267457349422543243076269026789063109992424704880812946496406889092750774755554121060782821959312087548094882718384357713887383514030001123576756535180033116778841851779234864383401483725622419890744072338731089621445149586010611652021001811166598802943391569415864875708008698581757343380148482290500013260608196766513314682845875043184128645115845933593928882631575932770521317131303317301674096770455525282208125772222665606599785698653093999482275604703913321729677983322920843895961885329423739384024659737838145067385513330689686968336815617359086061546848345443105695029539392161974530335483633803502248020732204715906195288934958730335741414621641805239174980880503859228587844147991563190512955915991201727024427375756591960565973678545654388014782633318836089613803784327574536602155649465239820782368065012749785899700378407213596377212930674393377091740893366093382807951100741529741773977126397796661428415851879063058070572719374699193500035071121149063989875371631120514461684216436523378300485376635692510367223264622663266077254373308793417415124728327202040080333360259863329955982354688380404662549666338151207082628407279781743023266955127971980236221612133821668551002816480960169271155952539477211798890045033582593578369881643118874416984508730505329071821384650993651403369216117566614439813251539479586054486565141010432361461023432162000568634144034921560477031710660323930185617727676724238976347263319365609838128422873542321313731146542862831486191175606723618175805057124129167946754018847924023661999496965286753677319934125672496954814767914301781891832344470486243144400780655888679895455452066724361045343359232896475948179528738634491784418659291858039520952534637003092211699249982827998954570429483131189598524864054678392629441354825782009077)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [291121621541477460303176515840265361408,4476666848432088471460024293377,24502874109260193320881697697503235,210383211504362357125723376014682503475234498079171433494861201445880743874980157776795655,200734117808355358642840545602935658509,40242836263157024156072184019195924,1481004570367263352856031381048371540400150,265862475865002157194043504385235359770,380176407275923842260080016913644009504578146004178971,271056646346356330119125865210660425411641865215244681650751523717136446434035265125816353,42837340469862738669863241236420648,5268800961895575607762986801194,5189572799381311270169442850859,43486615319706200879726026239842351,272548616055585690045592011955100887931943233667636724803072915647815924925072865252415540,274537909001224836614213540947688171292345058270826115672834771555388562913122998754547765,45434994447018386152554990564087865,138791065658,138791327803,138792376380,138792114237,41944676733798531495709248820713534,41944914447302065171209562179835967,5120248157181329974775091894336,139867363393,42269195287456958222492404841289794,42269433000960491897992718200412227,145238497348,145237448773,145240332358,145236662344,145236924489,145237973066,145238628427,145238759500,269067353400717180900058481296007362607088323873258464152835950719273564522459096089696333,269067353400717183550504336218073142051240040612055290780989667809563808445985131623684174,146310600783,146312435792,271056646346356327468680010288594645967490148476447855022597806626846202510509229591828561,44218049870799285927118155486926930,140938352724,140940449877,42593713841115384949275560861866070,142012094552,142014453849,42918232394773811676058716882442330,42918707850803954107855503203833947,143085049949,43242988661935772078342186262141023,144159971424,144159578209,144160364642,5318318563466990818758951770211,147385981028,147384473701,147384997990,147386046567,147387488360,147384342634,147387095147,148457953388,148461099117,148458739822,148459788399,148459985008,148459919473,148457887859,275035232237634620605923068273769212688293797682826636762121518441991478486609496596093044,44867086978116139380684467528079477,149531957366,149531695223,149534316664,150607009915,150605699196,150605437053,150606223486,150605371519,279013818128912913743166126258943779409097446889205418501645230257136754462709763600357504,279013818128912916393611981181009558853249163628002245129798947347426998386235799134345345,42594367514562262008261894023059586,43243404621879115461828206064212099,42188739131948003989034980151105668,42918905877679464124297081197402245,164836928889455914626799908256729143430,43162037289307330768059620097661063,42513000181990477314493308056508552,8762595218031459531729805416700041,42269611266746657269405941041076362,164834008103592057617981470024741034123,127614650230198544068040666104337930380,151547569558994949788781544544769546381,44542112777886345611356556604086414,43893095480028267547037878207060111,44866651141003547727387346268788880,164842121859836052098172418626199361681,159525209876696388606557190382930499730,146230658288971620890431637675098118291,44461240662433752828473741698603156,45435014256477161523720047385778325,34401264526974030852492955592595606,40242836246231619887554211526121623,200934070012576412912568439089661352407375810230102275269433030699931506890640076013377688,201928716485395986417762046630321920436349055548555941582089967966782518202895993735288985,26286993318058866233089087030532250,37159692081219635016118158491752603,1898644362608628244644493439967820917520723683656615968771867277011815217304343274446912034972,30830976061325863755319075576125597,2931508511770125558515583162526,2931520601028285667213412931743,32291636424574613711617968346077344,3169281252668908119266956417185,3169281252668872081673844431010,4437086614293784211702045218979,4437010451524426632295009491108,4437086614293820249297304688805,4952064843050818288247934425254,3763492480381300689683561191591,3466384448821147227393929189544,3644650234838872628229737814185,3327698894432680633322242054314,4753961791930654664802058639531,4753999269073784576075503769772,3327718239459457803828834080941,4912455596463784758257938602158,3941850147122770305940413683888,3307908780684068547398021355697,3307889435804919377075756275890,4952064842608042356492755146931,2931567749578026538715247286452,2931509719957967308410813946037,2753243933792595895187973281974,3446541139975180761164048898231,3882421773157893877671758272696,5051104882929962842485103204537,3565412399737351657696087251130,4575714142308998702820923480251,215350837706835706419815510222974326972,3704068939906147500674023889085,3565412400770423369019350587582,4753999269073820613670764812479,4753999269073820613670763239616,4575714142308998702820921645249,4575714142308998702819847903426,4753999269073820613668615755971,4199315081582879438439014734020,4199373110022220940639400630469,4199373111202938668743985862854,4912455596463820795851050588359,4912437462133768681051288770760,280485769175762097949789580204547709130,3565412400770423373417397098699,4833217762395335503453114079436,4595523598870706597417238141133,3090043418600422826864724941006,3090043417567351111140193867983,4437086614293820240499064182992,4437086614293820249297305213137,4437086614293820249295157205202,3803107770711898492090389108947,3169281252668908119269104425172,3644650234838908665829293299925,3644650234838908665829292251350,3307908780684086572791647115479,3149471793893482829642153793752,2931567749577900431328611145945,2931567749578026538715785074906,2931567749578026538715784157403,2931567748397308810611199842524,4496476307207549781085215987933,24014927634359034497631122274654431,281816538684205374286563181400411248864,34401432955729768767786889899153633,4753998063689829875798022035682,34400789156790314666822143133882595,40242836263157023597555461481076964,4437085405367964597072870512869,305740695368295163999969028906449017062,25962722369331634563314672255539431,37321971173552990736608852999280872,4199373111055364716153771661545,24015403004544226530929624579447018,24015492193046716318264766279850219,38944762048520955777487549300513004,244597423605431251003163463579737823469,36348613619248818930118715507742958,69726994843383657124541832676578945293567013253749765057726172714055678664082667254119707074386925807,181245115454917082018488752111769658049384592709872,175400714450346771851381695739424308123924785666289,69726994880059755297293206685971558042133521812960510976398548525626328570524956070791559923341269235,27341817275199471222264014216173812,35374939035030261663501614721931512,354244615838900883189965544579389298939,303082807254490927556011996220332710140,202426039721805770851237260044333370033627199666413870015813777815590191922779623768267005,2341300877963929563555027906908830953806078,8511596052705683594097042032568228370816840064096429983838157745072599471513886652051314201663747,1481023850745019859579198114395175669471494,108163253709872121097190598311940256327146248870152,30830976061325863755319075576912139,252563705030931376126233574522846288141,2204199759058675152267978094017888922489595075684644598663880437146251916233085590474798471439,7239232804119049745371730425634590856876680098575943128531986326591768,9927211731502707763148519125184926783104333372264973769399415896943078006687456329396589033023402300530039068,265862395022569459364706811967606888735,305740289611161948329642283204863236387,3308016375082032274789269707044,4061290861004377679168539867376904222131016779278361993321634560651540779856632102,30830530399283615249872336041449768,305740289611161949215212099532488087850,789934597633484797217825727015686499771841836015422750569937672495,372203474579307724337596985681841822001,244591987919657472651178308204752181555,40242836263157024156074383848741172,212690516020761455292052988652118087989,4753999269073712500876392700214,25962752094399687247816819930994999,329669314667782341296265610299314706744,2236792334680026929648273225020919035045317598521189222198447478242656541585450664077902289209,38944762048520955687397962955102522,37271235744338771046743984843775147452270414764351,2880193821469335973430541766318724724398401,110351135219755060580946622321881564847102153234755,904041075565377921909525143115272847847696676619229508,37240900967143111301280301044537669,25962752094399687139712835882326342,369545424097214182039934114227874371912,41378641290187205579067107781089611,36348603708474949747403141386606925,3763633938869511260075741550927,829430722490879618731146630074117024735892011835123750618359798098,41378651200962255605644567039121747,41378641290188386404914592797890900,334986226591506927531586890074628561237,41378641290187205579067105898109270,69726994851541250475061799395304224387954054680174593395901369925032886818114791808184426436756052313,69726994863763466029437765940994386187279304836637486217178841917589645795193183825609569559995029850,38944762048524497642419495325669724,334986226650931676194563843172215822686,34401264526975211570229864594413920,334986226650931676194744017943636220258,38944762048524497642430492320995684,2285681198112054589384017000684599709950156930002796476896727642736005251908254549247137487206,3763633925145079588652616391015,2945653665003042088581688901435088437090664,163707095801495743952019379278539381762534942349674,5665069926916418109239340080740348069509667183,228286848015114678893762991870033833163002636246672777950871621704324729690957394829973872,24015403015424558907461287151802737,24015403003335005581424214561462643,116933333969600480352114218839570596634801348811126,116933333632040372366582878374085937837115794528632,1679317275217739804563269728059338550342509913076865404,334986226650931677965469251263178479997,204715715923870747649659740058528389502,24015403003335005581428613681813887,36997412994932088985341109347817857,60668581112232381681842144953609831217031139583101666813417859,24989711445502495691966087917869444,32453885830526723783090145503746438,34238985495089327422093531833014663,37159860451945310204367207345002889,274537909001224836945753506481545467215784138793134043517688668556770512649027515767658891,3308045405387263858163117922701,69726994863763467243783702849105070003794651185015618975273083224332744017945728222272330375937726863,369546073282943220349425811689477052818,38944732330706457938591391767599507,30830530399282434370021246505752980,334986145461851586930250754379193522582,303084186616800300898129499820508060055,829430722490882611886499883763293505882429414782748005968207813016,25962752021863400093087530986477980,24014927625896553688260121381280157,4728248039213607473803321072649480717419747742,265862476172013705378482625205320030623,751327671079381300143742187551609514912241527158020512,30831451430300949197214059629025697,2373971972710146969380657909356829996652962,36348613619248819002193903611189668,34401264547527393225536329593559461,303082807254484882779267842521732225447,3114405128404368115794575498863585692045426701708126656937,180786690887019922300633359198328101291,24014927634359181999515117696555437,36348613619248819020208301852236206,36348613619248819020188510105639343,1644360053834124851057981014944960557259184,7405832655303098032860191661279645585153106096633852205490,38944762048520955777487549569145267,11240909647793338245559957897831933917141211572,25962722369331634437194090674428344,904041075565377917918433631717740013201130757940320697,116933333724601831631168808249352161979095040956860,40891873363221060705815666282469821,305741587804222453913786439643521489342,341258444614200906683808091031364788934652587824748992,2931567749430452586125570873794,168821191800840131848027118312841203506587338119621,334986226650931676047007904981048891847,2482843722555726864727908406820889285630410,1287191268524962315863497220416181926401927144965347787,18323802805698780607678654259465740067360100925303190193132047575837122240960115259688376710273484,36348603708474949747400941826480589,29856826164950110480508988338772432,38944762048520955777467757552998866,16414829489969283978913743081716961676645407188,82526759442496078066699066051788690538966950595237515094868039376225237784897947733173667245121988302241438177749,5538277101189095133310694581695896907311130415463759018991491609035959602663669685392190232602331093339884214101670959575,18323802805698780652149151777938822539618754683921869402997143794516987658068018282151835614124504,2901980534962489597410538748409165874567641,36997412993724048717548217946085851,25962752021863252519134941309999581,134470283546630348015702813886870229444198434118113,29856974723799896564157659196332515,40242836246231619437187652528806373,329669314608361220295993045049566206439,4199393671353677495840956226025,36348613611995264138558121526696426,36348613619257083251618719209003500,2931567749430542671314674817517,32291636424574613711635562948041198,2613538739826831558470321066137852899138032,1365000886417707907529992382267904340492472791102593523,4912455596463820727671933409781,2931567750906282192812317612534,13471261792859106092296916727057369904702593527,24015403015424558925480083706878457,36348613611995263976402144514284027,36348613619257083251623117523524093,113561278974,200727545010072261828227523481543580159]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 17041695401908463863667626464936441132619599002802759772788530373275911918438258019921610397082552671151995180946178274329698210340427828414908023222887048311484526364869329181012510790459657719792278177032030801219013913609241104301155111749568080939098286061074308981938832530131790516052302067639423590766046911764844038600428206060014713652813743515976336658151156791201277067371157186489610154663705448684824682300103929219486099729161360950504796611093944634499531367564478037761090319187138532866785168074642978401430791115749994558849117864123842919165962157755417957847368819946647659543015480652567119359188498707530927116331880105563410187195771593789338411173360526023687224070151557116413737506032032353478066669166627634498359529394688728517034922379233423796854256564863278134892139167198893908845961848467483428099365749998057987225063780401897765771131144413856623288994565134505413285839110085383076228786893156221722630445263491175438345305754865610464223712802731257853175172692039390074863831155434872525185849895454970537817387319984198170692058285587152790845509121004130770416465590876716602353884415591498653266532133514073691603145524324754717395345742738009517079585673512450483330635178667018218007374016174920877170357866829459530933933019895829213853384346704607589289450930440182352754470276201280730510410309289862709562843626274756587317693986154049607382605784421671657392086942835841989394038683866462900044769114764735465829523700517579576448956775757336276557495730813950205462385048760735425474336673578644499226298212230243776791866371129888455548790708915742039925298276267945617918316140475470411157787001076568428506196683942232457707399741015156834203501910331559481550835589865643904019069449974738981198718404651307291564947421764347808693212944100352208772480130541863153240698417975328364900502176089031976664493068847370916006866648737986369272978843086940103760039593207025984666074565747247003781614217475576388763927377320681276074532157020160292719329892854763401759503582012240153861196905630650181891468190761555550110169605002989954591177066264084093203078424272581513119447048961904414180413105276983673678560446365140632384050590869854097395950039274721216925190087953567988946000160229409681839616519968094251176277001072827774479662792923697219197990855609144863019254176346282625235229328035401371538646081924174907400381357480891259396754598403319928907698601533782301231626317463529657359014318432771308506325336945647629756089784688673099541268826077194606067167489724672492885040146723424533607728952421739664922861382124905776540692209283692568717910389595553606138876933055536830554259063037265497700909165974962772708458432926967711165697989108914231849675679181513555704224286646738725152593028195922339817210136191531495834519850472659835819080996488426045494684344636944422545031769568899546498618152866795290310869934793513901956949392687550596294279454096443140287454577767958993430432246986783713782812263911210514513080362819986998879710901540498380311804310519965564762003422822407810090580388210963622395541845034023817161246951645123204137046372535535107325889994208173594416793753712996229215966477623044283451644336715998037295479397616199257436643550624901709107190727555684221577153417226861468133605186747573340204597712847231175870824194794604354750983763614616981940459441840751052550781565071521332207546063153133722131605038709432021332103270305623364901951816666068685496718997783344160605770522287695700120371347649977201044909437639606213562004001776823782060050551028492035153344688218203795454265434803039715064446318215208202343325929388763014693539062156242743421195467003247004250089339999117861444387484252242076578933851526613896953601805742386952759367553248790393166808285662992168535444751928559448389984269700332688798632381195828380497682208713458323950973500002264718895470015295879726840364483123844392733990664527764306192373089876968128263616354534944001458211026463640423139471462248868825867788543809319745658683871032181062653554326936778866745600851986484627373723306968033358102892866427279364518822285807239613363929933642963082318781932327790665066008637182678039801543028364829665233563743888871888068688429758789285242255382827415567981101091860678921700678726097977967056092598566899722619956628507129816248776657368)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [200727545010072261828227523482348886528,40242836246230734317731287641004546,2795589178279578608739829265545847139147525213028744272387,40242836263157024156074383580240388,1508689152114743170833788578059625681854567967973317128,88431287059663199562113333663126607758584455469577,4437086614293658086717048527376,265862476172014912385984982352971143698,196739779833637423912041247776539154963,273045939291995474037301550801119950449816984387414328627158216661904816726163778852952597,446096283949101959950211608,353583896776798888393265819896591227418,1030085803425866628615685380637,69726994880060750368813777473039304881883581514107711015248682588108167018438265783419503335986240030,269067353400717180900058481296007362628041873070679071276428411581284096901749816018147872,19148843016445345784024781799430691,86177520164,41378651200962698327495732555651622,1611651070329456825902422628406545120238120,30173966186365757428316394266631059821801966170760596354721524259888368336401164999214,3683345481733777651864612860360941495310332297667799095681537613108559502088149553,34238985495088146722386423364819506,1742442458415038590909604812374814252603956,281816538773338266926427943360865180218,36348613544294975266037752501410363,281815158995070158871328370235706612285,303083537579696609788990885333387450944,36347989618887069809970807240137282,4437085413632196007489959270979,10073995642926072339894597483937322585071170917171295345834244527217016515621192660742932616714717122389416519,279013818128912914516444814641448255726383287050299788262443199215086163413887933726923337,7405832655303098032862185503273322958962461807224272722506,29856945013239396436858044321012299,10073995642926072339891612087517194695921435434086386209311018924482391116902889318966596926002083256469101133,200727545634048443732645679314963470927,364893775406649245656377290278042671697,36348613544293647100473241506716243,303083537579696611560004540344373090902,25962752096817538850997489246411352,34401264547528721391100839246731866,3169205089899388377286107470428,29856945013238510993142506262534749,40242836263157024156074392170273374,29856974738307892383735677410908768,24014917728420868575359661779753569,25962752021863695313034909334674018,271180037132861326126063841157587933796,40242836246231324793745005069441637,354244615769565360657607717522465987175,1644360053833817841928238240636792017689192,904041075565377901303083763644125965554756691874290282,36348613544293647100473243922864748,281815159054502161532197105640876186221,24016086405474498940258565040118383,24015403015424706445376282910923377,289786957275600183955413390601866615410,69726994843386641064004755558698980046151878433525454559565323438233709330889921256859592727219214964,29856974738307892383735682780535414,4437078158896686718790319643259,25962752021862366931282223063636605,11240925983341441521007394059237973753093757567,1377018814961397298710094143134070100016189727008234112,11280538132163766671033091220603819863560642821651993860738,265862475865004573717246933364547754627,34401432907372293315395946845313670,5268828777225788737570952190599,24014917718748576448615305640974984,3644650234838872628229469379210,29856974723800044570455812294875787,196739779833647096794409754901029821069,13046170502201543743410023302569245081415803335084165372560,4679299414073735643367220476964647990999722259167861998517223490412114660296083831155002106590479226258397841,22068856289649154070303106226592405,29856974738307892383735677411695255,40242836263157024156127160138373785,24015016763624011405781651561880219,252563705030939839788697532302248221340,25963197680277837977869680838187678,157130338433510667773913501818234581623533955619490,1644360053834154618443012178489415758813860,40242836263157024156133766066608805,198447453830527477713994202059158803312823550460035088276290066000444915946679356764002982,200732819070525075807874669437497318055,4199373111202938668743444896424,24989711416483701102559725712349870,34401264547527393225527532158753455,22554663466326436531393935880428208,291120891117240200523801915211908848306,329669314667782341296247591502758714035,24014927634358739277657348667316918,24014927634359919941346655232826039,40242836263157023633650230003931832,180789044280397931634582743388680100538,289791906767859638938543304787067804348,24014917721167018437698118224190141,334986226591504509679515244874985904831,206045106109574001941288112178397485760,25962752079892577412450068075027137,271182714549567412066571908728794913475,279013818128912913743166137778881800531022458196982501236443784384622730690314179359349445,163707095806951563424863613256766459896982276577994,348267877318712142683245419468543040204,11280538133259982205459231384879482356524236259778277808845,106266036593361150919302106088747426917494918754504456542460624,351586159847331051444157930458828610257,1256612733161757715454864559134919407810690526060614213738974910545536900979873324976599242735705674816212,281815159004973679185611412434631170774,29856974723800044570455812831877848,8511596052705683594097042032568228370816840064096429983838157745072599471513886652051314201664217,34401432944848993723449451261205210,212686865157322237048653658938628545243,212686864563100137711684613937781185244,4199393661761154389335370635998,30600058896057379046381517429730708140043238134317595353435655751817120321359359777508,279013818128912916393679384341699558928133522242299338244323730053684211697941021423377126,25962128092829455029901055595911913,170161873974629380331441511872281189098,2703702151933648721566110948075,24015403004542750683273349849848556,285803329829580036329624637465257286381,25802961178855216114506120667843767717707770772985662590161278360618019555262211889903,25152079700950013273931205525052144,281815159173344404860799690075618581233,196739779833645886687998519554443844340,2931567749135250637747737107189,36348613619248819020206098801793783,455984361906871334874037569268360231809686884429340598935274892054240656104195,29857420400348812579478538015906564,28315135193648142646317009315633925,40242836246231324739686423089126151,40242836255903469238423998906768136,22068687851210498055109441380162313,334986226591490000208712833665045633802,4437085413632196011888273791755,22124778551110341348594926967725187027143400209,38944762012252443247195142530571027,38944762012252443193167342312889108,195463514412068757861061908570277878272220813555251001971647282139085958964604156510804757,2177945402286097666895687446139895498152726,36348465030176330186136438178618136,4912455596463820795849171540763,19983809010063978008470333803460376989959363363,269412849394183482057630422354510742272736904391793445,69726994843387635710492396519405694243609056360966419498795667178803570756995074562978763688049711910,455984361906871334874037590223736395479938430792048633129575715712976524155687,36348613544294975410161736666749737,230707273251118795203213540437691443594246454356219285746060910013856768138088,36348603679460730058631044003568491,8511596050217731582585672934152703282906129547576875617398214442633749836924153717543909554985836,2901971892952276043554826052449351789288301,2901971893439053865579837921443282954591086,5308422302316066243667432840047,334986226591490001536878406972133350256,571203541923958477274808346070941751142743127751784124521799323629632450758987782018650810672187661949809,24014927624687332720740317417151347,281815158925738261787795402014312209268,334985658654310538347041256861419182965,34401264523347696187571032771795830,272038417400274489283451767,15482503044322155551780668790018373199425505052617371561859818288061413921637083454410,126832664939091621629812084942069200556393895089562862745354152628584288076695893747244025,9926833213547353970521852645325379363707007386108329292454022928164533189397244016965911514814898107889294331,20203587732119495415497749793348607]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 22767048516723359733263963951107565765465807099086975954068340973133230959066118569933794358309177580522302616212648096262093444277749491925572590037890954757574001007497033619388336084700935346370415401211948414960541619796456974310821128436024602946478617030807118075894848967875812782606620447746802215895395956024997929150290454482081445841550573551162447012056342489708587748945949527979134220607799400663351660659988770022117233425759991570483582978942999157363504138316856158936554859258339232514941701567749792549670060650186891396846334613765056967631717571756632500271421852809267291229551156601345688156709522419540159940302166460578672408877813564536014769222845135783511910812054058671170446128583178296144165094236466891032525367099937898610100474267133865936139873437721090733506913298167621255079778975081728279691502760344877719367979323356050073523907878322917308340651747038275705978616453582615957614432830693243326735629373043196290851844140297323907476018448912408563655471916308070368970643836574113980102087899896835266566327154377655677844842472632905121995450685134392219082664686677759976467732934860069063209414896979415479710144851177787170426665543616396395034948356012137799533714206307018810545007249990774262112195213275188956433505237677405475087986165848211123820654849037550309528533059113746569554667014368568586100566417496473605481980240490132476935553064155863140945574833191322754297831492773026934436896507087912499356851527508697912664897921531235138711522511554658074365307687049850786788862949791470251416098976987841118393494271223420816149930744584542755944704868210928174496234884616366187665192383378483219094244942075162993576942668021591859476689695763833445264609761037124053423167037937526991429939337877176810717899508655051240182708019475720939777462837520315262576877328140648480599021023849006501292552337912405495584915955633590307373816180115543174113253709024389501831297251171966250603874371908580784987415201434266150369081082448808885021500430308980130721893718798817864448521088926509893852681691432068029647414244498120008843186009802668880054849780711429541988356698407166241144913523865357232478779096096058725424521501689404387277541377613553549819864013892046078163891224565271744271145803658465618857213944609241592568653553379234712155429143753485462070077582351780599198395930287580729094299217324188288701450441049687161064940817003553405582384195692380764544689624175549765061523801712110900439555526994891537474211145628454278793380742207079798190955050764493788689212167574354254394461842438093164515487089378057815145511710796088240400546632073657697434887001273265880187827366729604873562375876655059461286840712309580723821203862021915622942584627510499160700474624145535071406701974984525784030708560555829929417523484164051106488816352040719716618979631165114337016883647900972531146059463546779986482539373838362402308803633756872451891253167934532315771318250124071712975716179972618107473783263230588561343019208875180632868519371835289092939908901232141104585709853523845379373255579086615109952020872889905902066700902727592693498238962088755626226313964794847857288974020441570854702689474384616546420882272037452778536408586966931783054739005269490230420663853840053612676556976979173373823419386186869149836607097891621309052452563248755330625853387388954066625672358431630919384585223646512172299438585752677564529881997832351059647854395003703811640276066203100724614686394713115744)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [116933333969600480352173641170382078465030152788994,303082807343626238195071916825347628102,40242836263157024156111775565618247,227315350190566762419493051415436926025,230707273251118795202723105946750120115301665533772737971931422430559839263818,271180036964461581656105927390750481487,27748455833809861944499745350949969,38944762048520955543267370710375506,34401432944848993669397455345065044,40242836246231324739686415571917910,38944762048523317050800976669187219,301058098604420250374249740,3644646608061341673967591005621,1889953982473165170300707536790210711626088309918684397714768782218913137319026104,12359528740145221108707423069256436807164657377901895130554,15482503044322155551787257035426860575934370951026605653672081382205713114148761050577,38483200975587119827938975215998479632226003846776609899641495668957441480984546756316800787238799478347212070390,81842757794474456921344618691108260911189543038211490874491193429822378234649815801684470655856614065013015915784420420947202819479789827721799506927103]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 324738168004760253885134707761705827502356592846490515865141913704944435360124363297897837623499356054848960140085118818162026997870154833388518970365889349136797898004644176491482162181277566943624215813218380981105835515264911217875130841570290659737685800735359141954720709647167172736130361978490788117667797103585601803175111819746428168505521627406243176907714798045514893245005637488268691963379202410722737933275449885639377182751415342721770960122637000077503795084992932364065371857849104518423356070065318320992875302214965885730839492090705228172293749214703842258152381320046105260374949678802447326916892992523287202309050333061878067396735003238371136868167387478681205133866425698748036017170433087764432425635192179262864469127866191879744669643060172322312514891108683373712898107209688462405197454888295090482668472134147390743157578812478314158136878384894109060126152480319989181807490289374462062139155415702388548749027437220242829386168048034069433023076200103002001428034570943480150623634675832506015248391358328281389934301945447775229382386151641529756986216388189482203632228201578426362494327657772136943715311950919020753731384402897524532259212863858168628653262556322294220623682070131817095458355569577968625228095138060338465280386855913337734566792209602740750291991296074586728332254768040483114013955323553183378981388149635435167515370640673956278971835578120689804952300362938003334110478158373564266780412029109626799324085148576553207472534623659427318848108370538654846366138892557674536495354263124243905735252305760124257372367248618604560420570428081843594311855852907923437303451631970123190446328700695808086234473406737487147885092445402466520656890542675132465559372720894279966269882274110289705791249364836335994414039601400973922886132204337365942941042972921799409275064125366693214662012129039002476806322266317076601606866942206100057949535687015310420091432723584377033246675614664148670211902724856732815558218311453817767273791525890149510732644342618532318300265200767742861927693195000895778118022632386074560663282887682542998982358808784206398973668863572721790832519274902379757312184913234145853671599968603070915398753968775797163020096003100413990804095862568055914678500794551476231853638820651446408311415050016847511143556287116359189032015253721229736090489825321209253652375022517735789789227459677140424457514523546237068957488719018265006481215525992784561440172466428584275764589560025319453434658246235402415392231259056822558349510615617085310815205750799108983408059551117561036973372141820158040935141708757311211063083737593399639743254959548395696266862281515571858404076924607577947464836623881747573852150005125816108494863444043229597432898327377835922120857201154812649474791673485683895737912962679713330440646560100019616)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3050580465614582504431130123821,334986226591506928859320080425771867695,40242826342710420034693485685022257,4282249478101933452294198662470003727112937010,18290428008262516513613075136396379799149417089250303587464743094036222008315698958219329009163845,334986145461851586930250752172117204584,40891863459698680045124049199439465,334986145461851586929674291419813781107,332937597488936434269849277512065419683170848172017432113437124580502235356788,34401432907372293261343950929174134,4912447133983083493446827646607,11770703287353832675223974678889524558792222358777036709525,38944752137747086360564989118160537,55661182876506036890938361972925225726295194144375898094568521934838701727,6794577987855721646519557080300550477395283534599389952724164714733229,265862475835275876673440246468148993731,271180036954558061341822885191557488327,28162508941786962305019908201548616761357908098678057761428472948180197064,3169357429163832250813862387402,29208918073457376189238369511022284,354244615838900884223001227105633672909,4753998060147964961446329065167,4753998063689829862592607723218,41378651200962255371417799433363160,34401264547527393171484336630308570,334986145461851586929980538401551294171,281816538129596146542946794053580529372,124973288054790075676879760345791534380006599237343,3383679019506195164679838232448158383390542095068301686511282872753890,25962128094038380849515685307490021,25962128094038233131441306458693351,297767842768886324823232579614715322088,36348465030176330186129841108852457,2814859607507362968965365026380577339711210,305741587804222453913786512211288923883,10397712944839732758694814219043663098028578043409517879021,271182714648602611815201425556213866222,303084186616814807565170953410467602160,36997412994931793837440328041504498,271056646346356330119220254646090493265617565324135715313558023291590050455499404602842869,4753995645838190642141626113782,1874199930892569947447004827468383324879976295328708817704367518936911591218541701979303386871,1644360053834124851059014032613095539941112,4536115777825355249546074103545,54455112777958980427514,231768110669998565020079765621071889345791465290114254000472079713355464252764080562577149,32291636405231357677767748917239550,23853123972658047252902510973787903,26286983396404664655827450216947456,36835133924361464179372770690440961,36672854840491326993900825301065474,3169277632975053047279622987524,3644646608061449760358647897864,4437010451524300507314308259593,4437086614293658086721343987466,24016086405474351366305971874012939,3169281252668745956693143199500,2931508511770089520916028694285,3644646608061449813135206031118,3644650234838854558846250688271,36672854840491326993900826643242768,29856974723800044120025480812863249,32453915507237153225034192329907986,5199430377267353556949168987923,5239046876671308893378708741908,5476886125610784634690838175509,32453905642403350847595833983246102,5546266388730122256313482354455,5427397541800995218319548555032,5149915193842761513585971797785,5278658539781617894542712938268,4753998063689829893392087129885,40891863459698680045194426265116446,4753998063689829904389082455840,24015403015424558907461287150886689,22068687852418981315028874801880866,8511596054694915816505588070439368271714304384044889851445338745985965097823337589934961688387363,34401264547528721337057643718287140,36348613544294975211994556972965669,25962752021863695313028312264908582,2693952182761000181303219724071,24502874146737336648951355551457064,40891873363220764783220973956243241,25962752094399687139728229582413610,4912447133983047440458673823531,4912454387537965128235332673325,15578039514540277747539672810266414,20122329328593268078390187820588847,19473292221276414624823875779174192,20121338860490201443845370439671601,17850422154415481065726518270893874,69726994863764462558108246007605274662385525971137915386325025837987768464990209504276382375008083763,69726994863764462557960010419604079404968010462399233601154153501299932671459471104552141712580484916,265862475855098635551324661907005349685,35374988619123491063346348387082038,2700778631646068283358111721997798110306103,16414829489969284127477428128339126327112671033,41657524977319446616675792362226858838780171886394,1611651070329456825902275018425158424862523,19983776343622017019636671540078572498660532028,1377018814961397311337922372282001047773227418799972157,11280538132163766671033091220603794473461703446645128142654,1377018815095212671564847581162046185396555404418621247,14274088619335996136739946431877354068587585344,16414992826172372935346372078371774988754132801,13471261792859105785240637401434445707944927043,110356576607101797108096330946540970069349691236164,1211817838318201631243715713523550522248257616115921223040975306932222651801255238354727874057165580345157,1229689590450486423206395635499907477687207346449845047391240532646319106161562041248050429070192010665799,110356576607101796620902541725073395621210079108936,153389468671462411344318836661557050329075138479870923054816226484431692914323930612171673490602663754,32887310717063413337113088666322112093838343511883,1256566527356591546774496141461840814497497641031276551226947654199950455513954214098453916138021837086540,116933333632040372366582878373938327855729099153230,904032306555553959089378686600246694100966922827079503,7405832655301804404521746210157450099587636540951109181267,384494083804714915624217089599519774533681086650708601148134697463176315346772,330041766593454182076882773,26773830569670458128924066040618838,8762595218031459423623622881812311,43162017529416284924488251405868888,41945072953197184699051416328707929,1039013189845401800795985219384042611367553842185841622040186719831202779418139966361536372570,3169281252668782003083959246683,5665069926916418109239340080740348067630391132,4728297049179121278206568344148675895746469725,1229735796255624064928539746775373517361581198896072172447257204110855077897700402567772076651419655544670,11770942771933746280095456149244055910325951070280915263327,110355506171332270396682402819027104447519955099488,107872386159347065404812297706829627713147262336835170689195873,82523071487762040016655730576507977372156319541142907363306966152732794082887238490491245386548625619638607748962,13046170502201543743410023302569245081415803335084165144419,135575674724,2482865657495024521249879846918316976512870,37484250253795317373506799905513320,108524213413721982187621044777635611778373124202352,38944762041267400859782167568883570,18056804426208666891849774064667628525293416618627287806753763593539210192345438213398965353258867,269067353400717180900058481296007362607087593077805639867619599799401108347183310699732858,2221506863867792269269239825649769678380923,269067353400717180016634942324997884870903878130617198454717649172285084790753388174843775,70000534789114558304818952489394792595731585618111019513170770184868590558955446373094219365801795458,24989711405600417246976269611573125,40242826342710419674392322165350279,36348603708474949585266953704742792,341206024041557085650171268753941021131258347925584760019560479406293118912508150303019241289795424059969780223679603226628923276,36348613582981044467807019990556557,2700651024622558960846742299249443842989967,1252389994361004062564640208081472282795922,388070205934956382462779285,131516961423634281393732153287770300077360129692680161640508766788418492926781867493550049233161756570,265865153430275555696502343447651557276,9927211731502707763148519550217861132483491312123182653106683933401375889490876198407352683045393279927000992,10073617124970952150466691589745982285619377356036247548065143467174248223739771610517719578569656226084888481,44542201954304300019425623144570786,5279133646005376947520297607077,81345683367,297767842154864438412470994213272985512,2901971893439123215611988925883110001844137,3416560508131028148570031524973459007942516473681234572553879178967206295102889911,36348465030176330114072247071154104,40242836246231324613532849448198074,18056804426208666795494470568685510925257214554745730527994765415811385065408044111188906096533435,15386820631308986423902272626272999617096692060395142428332052368217718895602109254369184286580676,43893184654028370315877685861261253,25962752021863399894898354881601478,230707273439841717100987346450755999987139213007191572947365440436418931924936,4753990808954320580500775772112,271180036964461581656322210144965107666,9780510690634803834428399462521194297764671673138721657332806060059271225272319384668899089956643477655756774,2221506864029813853147691788967612498321383,99063209960,303084186547469613035870263197219168234,36997254528934768365829408539549675,68035213475583101444076,126048834611674762593449163215090187654010278963792484700855089143817295194230738260035447360171089911,2510092235181882537269811296780290492768252,4565833596455534838465156259837,334986145461851586929980536194474975230,238730635994565108389068358953724147050182200638297086852805452555146847973040616221777919]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 315062309220046335513448116671556354774729384213655865710092020050818924553668156289174443638880108080277684132523420478204012124447141468719050703672904081015297045539888090389586266309894740996136524536182495735679139955046741324622699173944839115438058138666044214166366261231750790132715413977948525966936939689291075527071060484037445906224607767634591325805362085895483077081198633074848898815417815287512685313114429275644392989402804866189690765383447542070696318339948290148783835168372616036742740621564123293315278578945950898026055972801482495812002955282892652063031827764607579218119526790717389679417806101496261581390096340590822285824807799200674925478307473408146725055720838198767863295511601028151264890470507134919528898138477211233275595688484656497062661084887093072816517885377529106920197359419076329106719189164142276038932449554923565080733454405168578458748404791333192418311665894544868703489523170607471993670128887981845675434917892832176339050917431150217741082785308399408176460405561443928103927054753263412751519614819978514694487837145629502993963716606276860794762268693788600920082115837696298407873373097232450303807002093494354705544035378332100818179771439936261208112725902639063534309652007998396830641266841756372483556252467902975721516284803688646198830560577324983042167448332497750560534176752600711278758748418003503437426327008125897414369173166340576505567592196575906819199305495296573051716956491723438059490080527534873054951584666453151249448838845416778916884639858123234987033660442405621100465927780150228667193406361850708136224178464929785216483166014232586098079822140462751840118188546409168726028486517358214183639750011781363202239755414772918218030944150421052487217359511565806392230305156143507534217642368550189362055764646743766187004427341808643410025744316901573233668504479541235352147616244699136087214448850684750530859730665314503484414823509470166003117184576373612872560347779364675391211262616622589937145903744797966566407530032214950107513669800388580512554643069737538016868077759421476853412333462754618577563318739063314577379013473276450831112233789663693273755531776828451100939959716567238038691601457605495269415447957825215329864353699484287156176291002109605366600724825463333191401517281400017416992969220174274836536178106461643375354511435623584283195796667953245216900674574093637230206590017434022504795735883151875541674680542414834006700999304672917400224584888457345564565640298824158111950966419395180387461901959396195397254586222022004888752703603351209991175231390189216505772903643364300542586367183181638346751772308116554271705385034893997092778205316480726543636262569551249515250042483356074589547987806456548879819813883205986382573262152213905333066891804582461072697337014978667399721250245278541306907992413579746133220393533578231522477506044342316074157823593722960329578214231359982683347414374051799255296118488224317008718659557580188368639425659110828993236005285303351135436886511931740259952083362517437969932614139575053066384128876989472338077009055897815523995891607544922217611154977248109413288644890416848308689362729758123417536473505253009871284749262742993167947569186442278404234430152992586893456576179998772066585556547289654472718051202316496424322526769834339330137994436644134433990226587351676810533070829939033871134542760775530287014788457546451618207408675175404606165748959190847251841532399661865571206359281191590196971181535899554789938791773683608475799402636853673427322647239901282165016882005187974079158206633652940989657611930229724023724175247243747712911782418282895213836376804)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1889953982473165185115873865732846896186303696600065682535228158988442391911407691,947461096654867912561254950968505957326931,417060608902710095587096429137232601127525238169211558431384647753070757355607,10385623761770341198625959405953113,15386820631307954395911754894024916194811340027486984370006629516788808340185304501498600525209699,230707273251118788975396801778496311058265919888311455990902379502433966039140,291120891374724475140513551587831652453,1889953982473165185115069808178552180545796227379292010338142401611687491520766054,1955681867512130592520255190524013982426937171936007206344209836617750392710798053193487556711,230707273251118796207893097100714324912245031803527581579568378691471417090152,230707273251118798618594402633045988885992972944484344726127667277119921660009,230707273251118798617466438024483042627214405834157118719822287197595222220906,230707494430524547735075982480124918947856647440077263875692865954171396366443,230707273251118798618447283061122863555590571629877915044500268321390295851116,230707273251118798618349203346507446668655637420140295256748669017570545311853,230707273251118796207059365648955815176304286411048033142772044129094211281006,230707273439858172548687388434386786112195046436482530087578921896029628997743,230707494430541003182481785319909454412107678240155361652651549502322841821296,1889953984019183346491288342124593152519097966950466816342202461177767246841847921,1889953984019183346491289028736472987903503505294544689460957630113373894421848178,230707273251118796207745977528791199581842630488921151897940979735741791281267,1889953982473165178533855047915857507598908362960795527105317279117820110687510644,228784171251526275560766674719117498705605452864215474349078401322543382814797271998734453,1874199930892569947447004989237936355127742299583729154917495663789674541655778067781056536694,1889953982473165194990106560312849314948105665914739190813216632434214396255346807,1889953982473165198280312058813559980994942647581955013047745634805526996909105272,1889953983356615697198993219671528985264467038803257806291863845868977780603560057,230707273251118788975396801777034452609011840480137506586693734108993937809530,230707273251118788975445847625037729283773545791880710356105993704355402424443,1874199930892569947447004989237937560331275493826435811389064919661626433308023404875683012732,230707273385925115177927539196715516184695326285168379355572708294915619627133,1889953982473165165369015120324079674686166036691085950545312014008729131337457790,1889953982694048047905893745425026256653885721397380866581933456929082630866542719,1075203251673617099942786002877884227204698858899120255442465312981269033336572644242662879176597086740608,69149497586994179975320632209829592274713442082391638181016424420376894484219780918396649655091715941580659040385,246687868500345964360820297260536580277571833898241513024657022319768120206688573224198274,13350957987695533416771490237592267165234363895707815358375182780237124513813687824334214098591875,1629755613732364919039488554393587300443647936487547389368736051993954871658432486644451385476,1629755613732468670563346814173607385677410469608474256651671401938762699698013873175213383813,1955681867512145415716928961335028860607489816258934793440431802008252257067356995844039057542,27927755279727328559662255016805118131145587312768150623103947349498585750852000620679,228784171251534417412964464705395491676149002017417616813582731224197519003292342264864904,1874199930892569947447004894878124225304036212491883006820357561931620954416019721013047140489,1629755613732364919040151108562905860991921775717041480422778023870920759341656801267602235530,131250397751705040085394708548450400296285395357785194212494341506537670411707095255888706003142254731,228784171251526275560766674717912123532910633178006866644955488536023165270678492808814732,238730635994565109493347774437200485970343627345921340353253099063298420576473784622063757,15219946644127665375628921077179281608132043407872271708114076443037462873258167239581621555896462,1629755613732364919039488513947085281488403420318404882109060639518307294385039445535641575567,1857903643081864415982012603392995960803597607820464639348248557845610593473680586530907299984,274537909001226646639075285315032248026606610848120036863459140564868693284028018615459985,246687868500345964360968580268258386215473276013295749185195302845327593333636824998420626,246687868500345964360887700428257007909752763996896885298441404407141693056151288306802835,246687868500345964360820297266964406068271284029271556399288685724938653621777518704533652,15482503032562021488622329129915090714719169135282434960904987773169964290578150138005,15219946644127179708405864644951999890178850093867822403880755640920130550468871540131292412190870,125782203371262185056040165745488599596743091765790906619724961304260247500531244798543634694727606423,1030407810017379819979081037787042607896527635268145713056440029985083654170020422611744128034127344672920,246687868500345964360887700428257768027541033477770631038566870960496767950755891373482137,125782203371262185238180195779073076468456862616576916169655821023435529610085708782318924313309814938,1874199930892569947447004989237937359464019961452339158211023948292319617976832104965494874267,1857903643081990402298452279909363460383159403983043263672595635496314555225206436461464330396,124681802908693835303527747403070259954562307953201210607525970575725607935827852354946337842978693277,70000534789114558304818954300523502375044173187549605868981311844724813055736238443481897733733228702,41651125981635386431905672455315066056061567164014426734546424699281851356093151490769038416191168854266638372392597258313887,131516961423634281515186023376273958015401309605929586282052899090048933619979826782910401164570337440,13350957987696383349254937433169264230677604826032845074804431026984011721541836284455689053085857,273045939291997286712339530876397418936549877595873196741320658910741545022974348361277602,238730635979741911936153435970648148867330549433996260197310501698408558728581868992143523,1857903643081864415982012616853221431199151361448266749008104175706795738780152585925901754532,238730696717789376540316031441338973396756813521564198658854482069300511757993725374570661,30113257783482819782598149237168665292025602743550119390180462660328443863644672434342,40242766921589124758391021220962472,2221528798401352623796457001004328005935274,3416560508131028148566013738498101413644537829514581966924939996903383726435705011,197395712336280810187316311466308640948,40242836263158204837828681222594742,38944762048520955777494148786430135,34401264526974473574346326309707961,34238985495089327422093536396419258,126048834611672275673406401143123171080888554461795467778718790347647976232887014164374685538893504716,32845135914985606935281673045498313863236508560544718540899273464977160975399762075854,36997413005813602061590875504648399,40242826342711010330506043954995408,168454522594313792959526789841863593218182282846425,168448412380750668867677471053680850598978239602913,15386820631307954381074987619994873880543871280193210106289023432778770550959654596231475937943791,168454522594313792959596115692989394128205808509181,145740966359299476990369649346058719451620903489227243109374386947713167075178279427157384949397561604,126048834611674762411309109661237584452444312994395281629621276549463494240597554828778255276919300362,5159888844695209639769773318411,329669233399483760924227053562556227852,150108592584285406841629918290567698328454133599569510388418496285008715804523931057137221557258101005,2945653664272865450210542025654604991111438,23728934877907250036687133182407866278515843345,23418292496182222813163315893399616259304300829,960911027232220818239393647272359377425656651473592609,7847263242607742227210763747446380634049648053007063195943,1481004569150229626816968326747570483339560,5120677323338031513768032313657,246687807762291260211210745733510035262105622786340719961923948970243203166972642037670203,1287202231928277182200142455520274339261030427176411454,666208711803829251719395775336715798548923394207803275457286148612427234273104312586549373882240440480627899924816194,18323802805698902202347402466538129036643664685949816896729773203742001126489267066178257147208003,69298152993288192316889489933060732594523561478212757016266586284502300125633799294465986972080677840571108270417,213346448285699800662161996189672776018,15219946644126633295724647246928013165583126556927568518389747778400067451574848584790732641476947,1481004570367263352856621676858730246054228,4437085405367838472092169281878,343619555180926900069804938295100514647,38944752108732571758101295780602200,226794878305891652341554269581701221722465655738701849668555088916712901784555069429588313,4565831178013690097371721867613,38944752108731538506212998047080798,69450074341611374854067375327115469231128933308395165193188845468095717290517960307765595465916674579778977210720,271180036964486970131641859677476364651,2221512845718281976917255872349210439065965,102284435822,1878274002845157378463812184361721562592104553024426921124425058765971693672417151992854028660,354249240713598071790545723404738437493,180786690877116401986188154424785019254,32454083870705731396463146419364216,20562675591938804092830975099796428869292269959,334986226591489999765774803113902612874,40242836263157024138059985339195787,1032592053138872249233126606069282056674038764910655096979351313959399387724003671702616996376900851048902,25962722369331634455210688206873031,1878274002845172221561146662903816153689619255353824877797869020968466638204385607848619516408,168452381722801322473922770375560383682945466081785,37403289010289772681219624461410812,6214606715672175389671606275374653043831557022112633237104607585477119]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 21602548967909701478839759622482621554153347509608949678366704767367229155352587289772200647686566106616842729816309350708457393123981437354198099127393006438897784012972049035506589226602701227907235983545038411439385432522216574456040627671075892536715527873040800115556149475916112225132773073056002351952330808982892240943941461768503011636317717635508095041783633008522736076836442789000309778003610252682275287814729167718237667731247549569133088635904955425501706275858115520446807604376893481139535988657932785491354316482973092927699290184541387131068254089267889252893132977436193063921679720500154048970265955110323227150003876978198971452893708302494020310403827004226163968686925894600611235851622730974366475436393696922424299131924702477400324861250329382678043452102628886534614903587097151778066478735242916298608952955486732347569313317578027433406798111045368754460059803198088820876492983695073687981287389552620237697218628752812989050509430694170636903830061162221544916474060864016041542773391585275365652993057099015482120550232303441313974811816842435190537158331893031441638730476568277078210335661460094152853823693382023256315837111921063508620717125968598621765824759009511413951249692421830389278158780245434600442042503897055338338593328310992123990090770547156045814328267959896688319232524906942161873758976013242320318585132622490689347838261354412453320130626402288115598735443505543695056356003039570319932756159885956808924408792454851990038372606535737684679895024283378408081924017613648615349998694353719240193883601892811645722729492148937598833573130062110918621197506801407780159712945774376853852668377711232029836937369500016103307919004924343767639727885056611883092722578221956872460025123286972106011043084524853931826342306841716136958010032520272890339268433854602647799854963818056454175942138514187277333984921258453245532662863597454285986836855301812624126924660179056917417679558191161483086845827289495713610311682925743306914990749037297474165004480753440414673985511939932649522914237382337279574189942553645371847068873761732015470060895804280291995556977989265367611724794018250757165381103211009658304022424232977427521187604219956987196204031297269579213070393184704429208511774600710283871565536443747710103000660210859995185542069586684043165412708138935859339479678167554905934773061946413528744008630005495421556047276964564090795885326675376005965549286168720573889706774907539955583670340378425622781947260839061602746459602212118500182082158701767430528155133623879892379187181604833297192442104147940313559691688444463829144691896712585574096488292082712255472854288891847115966163976960316469528989883038564890445511328004285811685733418152423952850408831072368273147659922331597115075090987026893143893465370046862696986560757654582765232962371605674798135360529465601205816312314900632968188486812924771704312523137926649569697988458280078552411488426153473233269587253746940495710253620892043770913926660153994360867424880113313338513955759020888195413640184753580832324983595035939501359289420511778279437008588449187139766188967473971691463035503057566375817023872058089192815547490040240225625506548869001685403881447353971466074155319430634336633305134316198584386823245189708155052159647065490783881834457824930533701189774721737957647587521777222032382)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [32291636454800120439294718759772914,3416560508131028148566013738498101413644537829513770442754988046818944944718324550,27988463682609382593065952197894721725674758672697558469381911512148855162342519972741,3179184781838601199931174560646,4565831174176352833925661074314,68035789762595655000973,27988463682609934732793441498028855969037893804770866850392349086692405859377874543513,229281494487936062202436720325154286336419623569368928427187074824157232582838556696322984,15386820631308500771537692165335642903415776716817277587340725197138043535416492232303797615043535,4650520324677770210999981682947159215682325473758134353366292006833981940761006221617495488946726825880461774952343905250,1710426394939786307000262896875915484271762470925117684392394789048609185280241605100214611305350517065095030513762009217752002805821206975554559]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1419566900060345319664247872352205080567333734440947178454122188787914866219444583858264234946345158456486437175716540658281987951380197997884067744450600190171108776836342130958765578217969897260425601513530874832793292834479993118504257985888745349980779310889904986477283278656960352665212454024469982097571707363261167894605860758179870707857557590792551074626838741029164247016867361635414359428967119637470944652606702885264741772220236369532883365408621477422307543462422213215282954399357738084856862517632031467698425890849732025850221433182962779718408423765191438576574943051154563700950667774134921431634773537206223041624476561069192292883876755216749071743556697287798803205800953470181459584721111778508319678337779452173971833313520603307680619172685091099197659459013982022618456853032522649574010256949841539450958531062299123577131397654254460883027117034126670241014677753803333189669158899135317413097391598068333337326820017414158524351003986080790968663277817381877699784258340211572816499179404204866997954495500449841807078840693739808042154756307563358361105245974508976099721221956672775767420439896851456504056625739605337379765734619314369366115289779887043077513573289970434191218939364921222849591762980080141661475537974971787373783335628428468035450394640055684351628890793263770872374248643765145480304952814712094044782481636065742645564982522199863047008231572494317608490096392124388492947840838869903441996960297336756702019993640762421918828241079776207100439786401879897772267976608023352040907986785304047592392722378261996124150114001620828424576264582684289279676454939881096887685370475238086162578163256945619185002206324440189764642759274610006969870657965021232470497295331185581421107335046070146382964897276858484264425374832244116892386957520890512035595253078967536658163927721851927152775351035371220261416375519706905899697938631889689128747575556713162383939842670813374597405025489320673942404601856463229309932554516408346972987649122110860369327705481799651952127706163421629849862162401264835238736941012865258286262458058886648508534262619779660164008669600537721787003393194996936025286353583855117699457957661524507011197736327635097387669120043990136823351504631735917300441186547921966684378715194731876288331482230707649014352901723781142644749535120793227856880934710538476888798393562475607624730301183527407994757573141322944825469212062053049476692107851831178031701189716947516076999732975556407988128945360806922030140644028209770703299660910050510413880306097214134804593247882539286977121532938222385744029587283668734669121030841503056054467726629163431694330242636914636159084517643716040261868220825768479137899118918300333906130298489727083874775628503027420021421431424255418668022596729580968917474951576155743112)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [83085918178075232487210323873182950516,82526759442496078066707218672088830805141947232386238576127604512311718277087498829727624866914348322081441653915,4565831175209694827199411791107,3416560508131028148566013738498106529167888321087639047251048434007534946331239709,102286009630,3179077174009660196687355946271,147921341859502394917301886560085113067768502497525046278077825838357440740728614566871314557194282309,3416560508131028148566014081783096916836774633516171829364776892419648327019242909,29141923337370838670670808681125203743299298156550944297056109530061679563088708838816,15386991744320412898036905823729660612802182047209932628837727923806824645663521728629489392526815,27988463682610045187747592959691088317643847647701574003095128609942134027526370076152,68035934126286244685306,2439314167963033696482458480210975667955195,6955950937524459640478323132478626682052513208654470988686575949424127]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 783890448089919987948500176702657457181483016977067350272687637118333881523045973753262947119170471624356528722849668414901551562104418292006301351564018118059842330332744732190120249359482485116115057440898096568097858211121821647072364651775064441221664469428777261813579809920462578135881598249615830719181506392331211622095408022302322600567695010339944173339203357274409491611033404089493864994407467499262399145480886638718718659182808950373621016418441261479193624229317067045902253537551625161932138006114308153472242609057119052744497537241309134637757997823603036455778462441784618265686536530647625247034579709917069537886210864657509415514063163759943639694717220717087891625340557066982249497912672202071660771148942716800618320151690201388867132912083658813104871398809042937768788001333275211116742155660144278845231159900753481325635193827924205797944456457979162408780647119099564594803073012854291038785224142882138148783238584754332292324144401316060907798488496780064458159885528865328622622695575883549909536336019597607048561566573460955235751820394017093540501994411110563284283129666611873771126735803388946533346836826756175833636484858400328118021861068330276693738694165256710294732891036839845424898511176501649748759434792650117924633204074477294821466862419403857844651828600648925627588205300427876061736681646470785340816172550152941570217168764215411215139473185070853258280718835055531562124548641911569063783618045426911049760122173964044885881477616510899864743558664651441355631673470796343028106332541248252066118775968202101547529194969237916304628301035425816970622743700197844047981561690754372995781517665747518379760052511638577208125971850290158258115995977892652568451163838011708004476983686304818938946264664941393582100678707130207778027421013844624984951697213442471719682100283365849819694251370202450496143020498542372926860419663128506600262127846044476932892122932132991033832142904566580494861547557793873873673850490327082785446559553275584964636251493086688382244308815047264483136309200039928539974843571025343378224031737886508073571976074841824250638426514990347409599851054170498667708283984395868842858230169119470844728522136997311630825718737881068656430360073619818561677040007239798582969353762322409789622278324590982611942610993706644438556533744337836576775254111022420067526178378747758977134329627257377804986651265315053573716272008852039132449081299290650863284165066361172579165948645781407556921665730663343745584754463515675418138360076266634488607090157806970167974673978296975078925085221499887046276432407780907546078859836785836044434542084930643446823197924842482323993632374411942690453194164381326172499227586788241769502168708539493637503019226284499811958215778986545395307796847295675327869093164)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [13470951455340473889361958803792467935336375956,1484715410006742139366823447200302078189708405333501614,610769579245090012722635337364937363426963769357786987977929156880206342535351697373960385991875795072318432377841334,13350957987695533416771490237592267165234363895710007833871299556616664250804606463816547468650390,15219946644126633295724647357342474740898571835986328896481625996403485000232636271744014441064345,246687807762298498210639551938587365680033459110173514503149774510092883301946860524611484,15219946644126633295724647357342474740898571835986328807278645202280992434089763181150568417142685,3169280052597579674625787307939,34753566459996380427636555832741417969961038425321494710167467,2204199759058675150458726699673303430975176511008714489371979316844254241677545500677346240428,81324305640115876021419732377980683480655910505056784013515701518815600180184254404523851440153447148387373229998,366309541181893057318070193,4009416005026060023618780066093012039412751826148155020631957563015995697777944499,1211771632513055842871579116777572489257679542918419454782450689465732092515792917876012106453383670998969,126832664776050026830565962382641228968947690991815282401050228244596236549482524839094202,1039013190391792271645033527340373709827056894340850639817158908975476213939669324413280561083,1039013190391792271646358743518797499526163751467453089762921542809566195779977972375080773564,1039013190391792271646358743528670526870090987720382904858265645839462610973779451555172427709,68845159485683681315417623359571466431265526011504127129831165695269149456042744425276560540674656833481430116286,15482503024420169277358950129941284134821899416739881854107316239045845214236271290303,126832664842748080034861529971959643661702354023766351620520782595279892701098144979593152,1039013190391792271645585747937829983725898295063807878007591121634579527679601248842106906561,131250263433624841792089011620219782193503021921767267849941585452522728725268993227141590312424679362,126832664776050026830565952508207814252984821570900970226148681070974115128443401016551363,125228615589883122657588725558239960562479017420320974791896561155686781477922514465808514269210322884,125228615589883122657588725558239960570706540206927002445043541739393427146387736540481129188071417797,125228615589884614748714760682274493641689827059311207825499380639597822948091469552981069694662453190,1039013190391792271646358743527025022312769779120600070346628188478031417854650587293941868487,1075147203240234229961846461225105487645926605338310423032700478791352750845041865930679821666130283571144,1955681867512130572618268916102292109013236930756235662643967855001938370242153299353375680458,126832664842748080034955901303826572149425618285945865503602496558701665069086137072592844,16458891953818143569227199245614054489710503892,690835867516927588019467728550097606980338561779508020187578620796184408795070190860316560913667853107856061422446550,15482503024420169196469234690738371126082511027642507218422082772925835617556095936472,17971703118293585849656297117527537207591327932187401262053686968690772102476491499482,1481023850745009956058883831352976476481499,126832664776050026830565962378824751113832589087403122431739967063606004439248391855253469,18323802805699812865468530040060983043129763586860996986131940923517470258508228759178330715531231,1039013190391792271645033527348601232613662921993997620400865554643941436014341939332141656041,10741033854918517768612084730862527613207647232101650671598,11539372958628750217322313537179540816474311067445819446385977876538005354150511598999106342623274643607849679799346751165789176619327772982120097778,246687868500345964360820297266964822907058399551041029869680070609036597918818752644327411,2236792334680026923314678637498154458592208797758705019676187377309145268146924482865792624628,38178554669696620545214271257368868691620973548028790597870593561012093912406856946531160015958782131863399937360732696946680,38178554669696620545214271257368868691620973548027884757412146808551788431237754234513659449280253183682524068079168416983033,19472896056278242406129368826423294,19960139378827648578792758921865215]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8197519214350210583095387065754088859365799129156683898444671650759711452392857818037047528149614818299356540985672322849810426406549903177842255723874547404002486844350354144405891956594307432258298792657021776034853874583684100182996743045091359316358722014423661930883599980309843569678592731944343159406111212573958797571499255857804881702613943855027146678604353106084755596458698754885055371938320391595549943548297747962057511848472988174852855523267340835806894905883647223343275359448038513091404305092828729428815905540717556427680888325754140573374007526099095803858705436048741535409493023165625428940511476372866757676569196026912506664743474494977236027486653627204948668353628189936684068279031977134294283384449747686971055528743555359942805905839220613316095188841125713622424104940897512449507545753188533728071288294714526577326845057312947595225212979632983504048148675510549020010921360188293291932867342587556923892133826254845181437921826343529379926657301902076475792492201475403269791678282240105372504253610342138635573200039569843516139831368087190696758784545174836739190880208575288474774701103135570576436514187860517279892436864088290134682143421060416635474151050592370623029277193024687635249060392706408282185967048544548918735702138388521572483596382684589911028201872383155948228766597347693912658815367763737126964296345664038226185066457536984702472820054621029490654323553216022588604700103601825792151547152405015967229957587932555420470797850399060919941279371696138421981968535807378057328776330715133920209834959094331522132172692493956993224187095891994304238045044493130643332886137627456557843448327446610126318194813784358207097764309813259242337901601669593379973720155321926330044181795478713853106398529969192698847228319642950263917603780723268548590975382277689975479753878634306136720887125003419362557173750196169155276708863507503845590685095612376874699099751398423522936873265779857890385846889957751386040008863588504035437910981041011658262836001873903380912196599223153520895183892198202384112620370318865589904254868098313562817425144501486385443932577335039695366134971347505841770685497254163113983392591595187539631937888062974301878565520904319474914154179537934116454515387222443373829752356055669557553202588750189371634265742181282483035671755488765618329602074173011488030851143581553127740619337702422261451190632665299696279544211464042123708638863885487118094025936326391643148738104712091530836180418990201449199662064616519153778933245245430374841550596249175774906140362683182073213570538968668468128847462449082789719424841103266812184721532912071749785298307360512817953291566389212017052054162254418302115429645164452817925441772707910253652463181559180751721227540278984201539380933027561898695371093948550624431242135746494440122164968829613179630368512025452817891124137519200913506608862582998023395849793889632664013577390071075079396)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [334986226650931677817625082695322970113,11630833820201538954709688029659724107242189121171058053171819472887381707379245831317009082171981899390761521221489103143687919128619023,164834413870665059606058049952423651345,168821191800840131848027118312841203530778204547091,26505038244037629411324948559545402427540708038050593918657091619359139863,2357306247030429951114795395098,2357312293725581489278889863197,129132439583,517877265604886044936765464453419881684497317377452071,72155595573908032963814914129291793162879797952813154882422675429642383978096236996441673437580063865114399451181,8367254154673771582428423723732773339809594108178186422800395953844332224482789616004429864782857802713507887,107069505615490646057029528997785546517995098511407721356568627,20690355684475592591030277569095733,13069553010992042246355860416995210182237063697913593571385,42270324398794924303762783808038970,2941563158437869562961677035580,204721233283988656893051901059554650175,140912771720077915987149649561845803073,376413619121417706776638684225478113594612616631588435318198630602076430598544153708964156005403188426617297717661697223646849091,3327632183596742264964794106361857637972698156436863379567631308377403190458001476,15482503024420169290840570173277458432440268585903823797302823077834010371746051500105,127330231023934323910477759063043708298137204319706320096177609371089105123377905515702347,124681802908685379958576303913681178941280451278120387889387253657631025419750519490613743032545650767,10073617124970384778914253744649497778921201146729318852724566566045349090875296330343331678269086022167504978,34401264578959464535507890432223320,18824324472458768444223765541562457,170161873746823022709240652655803181146,332327689500012871113375186846647724123,15482503024420169196469233887073189567356539482791592628365541936321140118520177207389,1256566527356620074729188469239374508891920954883193281971017114271570359869086166285829515134487098894433,127330231023929800560906923247300872414306036867804010557562412176150657222772025513814117,1731607910115337123030726164790747831472631304215608637273853524213071130627531152704108308584,16588313339014012729940175425426409541916069344724019801291794848669045052289877730915514184738933,37684709680445887533493507099177818796526830948258706963547112412595653042148705041210149605934174966649100920465540262733951,238730696717789376540316029797643079611756039916638363423977894173783270101647474807089280,44715231907040337176705,273045939291995474810580227663686405645177813240731615653157631492368249449737533220530321,676051998630113588939690969618995111328957552943967986986499285141335967410405349039013665292578874617012844921170068,30659633409419539115345529209568797828079055037977010710084013411319012359373490563232,615724891364701070168726719993304947896956272242737497177545579453506886117385266445912914585630951007238281620957346,2057533168762770038752759957383356150626869519195394426381848892547748053154482076864966371501,9927283403334457522145963425046462009153318157866289168905289222068972254355262503599506024844138940732090542,269067353400718993575366080585417218785501593189349211971614036819043938816890151484598448,24942215982900213782578127844313683543674955818755642002009205823017029745223510549073337840240816411245965003217596629630711220702619831,29938936276057447151195980998289659,17201286002218911280770969779349761,20690524044321821152675001957361923,43242770768773707496001981810649351,25802961178855216438046874442510000561473037940346661906954482386971751646360469317910,70000534789107595111531494718356960694231246068614835814682832954335759381318993031805300656671140138,496997016471494484665882269324362563258021601437890335991224805693,238730696717789376540316019921601868615120275730123449188145075238257800077597587307833787,1075147476780135128662683781696170128950858979251462505179119297978755156469343870469458027826970670246398,6969753439595236753296795670683509782375710031912525351469850678110719]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3285933701439089611524014462076342095523022936631588851575373007527476198846668654566795239798167060098135071434058460072511754594074989414623460908329523547533936728200803275587254948113313451103718529977186583112636790380729667577219074619750958528421330737008239849065360193624297415490484066793663466705851058834947336419519274672321047415054030316999798691378804581000256019288614841752511676325530175493512855504504512990788695154944774818241441643254140274792199526831746922294164129261259836075993684331259076938561215428332967819787909300285395956390611355024536607718472792964398980671324541133823191524417526276351478985160515503001173812507452734502115611793786240017236302631176992948181394626846761806216032729893724185224240398682570955374755858414306183483954590124301889282995329040168566744607232748283661777329232440211791009788781639619440004806220038166643682741453897306879271385381446791369532422610003329269117263654716336713057121539272228356429115467178496223572018717752572994674339618651519509429615195910011221756255783871672963164882047622501401203869949375315921988773442289311119608609613726259811567154828853172409419275545371079142239862172405161995310103718132974357122062846031185832150689072656536532334911839484813886966979048194426592320979646692048604979464589229904874176305769321363548557658296288166894786975022303376439581160955421538841547322261195954249686505972545502218495285536257349202908417703965813028597255314130727653823545403561751042175359343552869301675744717009137984876472710449783855111912433115270891350495731046122276267579506455505426284534604547667958628351479426613552089223268769403261123956326749170867488980469323427682347162906181656244808698294944908979238243985337741697166529136266267424945133028930378435861572954428661052370194616989672600536120033975182811322030489943877675725138769695303286855400312806497851681743074429368907722896979591274197951366030074983759280128352496728801552370087063637070230219839798082335242381745818728492398513725376508583402431561698406379669720111459655451901170714479844815424476286846558112888612231457988937533123233730059703961488920376555942073338955946684452780980491619104954072379511774166410587162993588767197706288336074085706543764044115947828045554560376544078363515863253581915805969406381606510863128231542731997752938649928105808944751162427235873299845288268675899051556884576600294445044772050263649408035150719322648095062620043751236348511804509278314662724360449415687561345940324270112962001777908208998573166595328956359269181813572150599595464185117132100218637521847318630795405218149425675790788178829898327009538208535812270503136951406172976489526270749776658619433925159016080456357510320759995262989012922996160866633050662855721435657440129021701535847470751497801242302326014693154550203384741943429270380229784514006598419527433262884540589205933340064291249157744312233153848094287742298771107223291947545302064988976932884022665046895017871985129076386613107212994373366)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1595543628318113861989753445614369942688927533720775187,980096300378603354955434094892941664889421,8511596055689562289329686029442884281184218862660132555803835838937230981705663514599676383963810,24831626732742351902587143489098241108151834520820592146328576182102299503757865069230,38483200975584932310215812713717416856551351264592731013447377696051500313246962698862982512333553808408612252420,5051103673118429267748898941801,238730696717789376540316034734155893338960261891487271127439299962609721393159094011505515,238730696717789376540316024852490938649792927627399022494912618284910313409492927975598956,332327446041756057327644805706848250733,1353055303008051119527581020855715185626376378377841552,5120252998197883295243964984212,81927092624361278849208361457669829140979733266073187730079060090443611685027588255289871338032719930039126797212,1039013190391792271645033446422683889680661253389690003635263144124234977002391978659761204125,29202631740250463262456438683667964890072537088533355433235042899117389122386700872607,1075202158048254706447530870981290836468835147836732039866282372642683616211150196124279046124426491964325,10074067314757822029627346029307717699517606952149367687065128159595031250786487118991609019618900306528119721,238730635979722008403901299374574322749079316731039058589263836172326334744948042608749482,1039013189845401795367236928758500060089331798759084199248302446666506928932472028731384376235,7486884409194428090187416058678657116927947627100192007881402434338175201446622818766204785593795821219425196,44461240662437147047417496931347373,36348603708474949729382141777062832,246687868500345964360887700428257424748539879518666358768832789291239637353192522246597553,1043089252548069981474633883129234189161904324125318307365096656930532634488767392148473064371,1043089252548069981474634287528434196421501244130544612659556761487708644594531595267900779445,239228019954199163734638089600693949540992520628378843376079694015335536372620340713040824,17201266187924727652883608269269947,2783106833409340887774589135807,70000534789114558061948287493174803341052340297969103615343654812184885913199903495387043474870217664,15482503024420169196469233887220309139279664813193993942971971617948539074249803017154,1039013190027549266857548806641771339772514619526688777689260928452874960211416023565748218821,251163777628034043146367263556217649703403468247515188594650829460771364300921141725834183,406205100536711702266210218061750199909723517483000323827117503792951281134536,2297891166231496493352251141065,45600675622578395655117,15482503024420169102112711560988956191416402402263665088274069076166355575018164399057,16714508108865358656111707921329107,16714488301824730090027308998470613,134831242885678234715287371766528706132179909979099,170161873905298689370147355633039715292,15543241091788305732519414346071532414548438933226265148896317960437110389312747809760,170161873905298689369823096459868449761,1211817838318201639698210784373826668057517180071951021287381031910241707777075343089633951539462249458659,2020867018754834147282391470714481463955313715456419052630453224772220551536399839658571803620,51428123573016759575564746628170936256559326041389069604891623,20122250090760527272233927831235560,201928716485395986417991220989546799164216715116376012137229993363003522744089564804623337,804561778618471606669459861565270277115534888430064297972878020033324745217180933470902734004678602529558127517202361350690379314394478232318460542197509119]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 35895652029879809915894748578588204759776595930864691795704126916505782641043471918056771862906366755363973460199996256591689212752792458558318883747161748439114480223835005494348876770873621391767845397083945462402802901860118299477363514507407969744010503306320812092813970576007655553007248992470304429802327278435580030204838014041213739597093720532522167205335243670224408700040374282982758142362859611382884437038354041814717630537649349715165346848424875760673089988515994561598629058880664743131456641716713236152173164539515498636863820563551218620923550868553338254002299984922848771663337994947550338892763752929947643780697171039931909135982616473431562824374069998559993931330120478175750759228774415215313441010668467981976439926394752290317038407470310069361979619894578714843130865958244285540103327255113156776729941183358501208340857191203845296537074877841057812033700928629899443932022834814467853518421754183729240074854039155193974762480023429813029198832651868868565689263902225299703853772243959268650280097098353094652722715439979570828216460160603235937308341415369984538343024115734099696013086523659060625567830149604132222130561949153796875460231242492554957681028247380447057799027429479358571371615177001233723684696367659718029217742048450660541396552403336043980136535547797875943695988892703766419689387906486780710693627080428181559591195522211736283887048777242728543540970880159400744297041751915592415207621478539325261978740009186980634001797419420229371895000230949298931236194665023166934502014827465724022929433328590039094220416223830266159369714805646396041002563070442933592814128313294356171936852639099033512209733886440482463848303786138948598076020275466960208385565894292580174153516205305096951278897126881766336119062792479187119369704718464108946068093268468231417436718162122742560725218248082394479630511832748112368558845695469536537955150846482313387119958728061652564882494410408918752407520807096420068387864006632821042244848833033868315422750373151814821222514064028564064987078987157153878126381034903028183088111029376603035585700216809815973438894585336032222238518025953124244572485266020383368789236441943239567181284639212374888892615395459109738406435874625009552908813795793822755585552839791228962527169822507454530041607607749272662023372938668590042184847604881068805730844577026873602376312801370804327714557480593179591672476421953111504947595417450405389531739042881731605946125186533957736699170952539085705529121812249084527212099726182511557052675174477099465471595266938342850757812808602122310627071509029356861350626357941926104750187728494392597530835820221834056362630860537584410876322185730656858814325399467062435813028089506642425955303742794882438191886463023099043164414685020657825194470530584739774104737333810770783510478598904531318182039897334447669978672444341326737158425458518065356542468028546403793814328797362794661892215977834322096585741531803688670848558010511854316795289898266204572145)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [30912491999896868960610888929029138,5709606073129982281463646862395991272282238007,170161873905298689369787067662849420375,36348544258338844324355649970383968,29141923337370838670670810288063248002289573698513036638218712052264673345881544141934,1955681369946045729915988169489089955000337351721891299252186770083358557409431411318665587841,1955681867512130592520255190535531108257396887614600891405280491635352336842613552293196934275,43163235680555913591551966535822481,81320617685378829934237887017782461614822671347686332057358457360778094207090088122515073720207875375903602715797,126832664776050023848539664155090339366373510590708520416052544759094788626018007943064728,108163253709872121097180694791625973284947055881370,10294243181892868894741984835256718045834077177943276504917939870811946721593190939266132953742579139445599388,1857903643081864415982012616863095061144845194822505290848835845426385028363531436930294688925,69726994863764462558108246007605274662385525971176827867418961128184941573661280539674721578964823198,11062215080894223042062364382381498169832287398,886037200932087448028730992529014896608996151038946478,140908309877202263239162749585537903792,7258416750035660559376935191198628066203885621645651586226,12506121516360530640848624638237130470435744526861163572406,24096740685795680776207541088562360,15578673360389326224006584719944889,334986145461851586930250752179633401018,28162481978542656905392624271460688315797914814197428753795097610479217869,19105975209787085625079459891592960556741762203133619585527365704083418327,2281607126159563508242509865981049790911113723743017714807121865316782230050622382304475557082,18323802805698902202347402135079064737360123730416199909366923886710129023564198697249920938224859,5229203806485559941890411605263,571203541823825910959723495409215560657531380153521427460449727554580823220907692601065306720887858375965,571203542558099999920120505057663321331283050865312495693278589318219303940308645393065734758517898292537,2183891571802045745886505579565821126037540428369140864416533756669301148886271453678272621927,225985960004859883121437423467369737577,107677697782156332955455546982673157297491663838976164132892011,9248461621830016589529732179304808862797896400036214740982058460412224130260515870324439335472632039297592707,314022468434737111256451771222452760117930234808231729124326643760668414811665497580795572157415063410303141579140499,204715715834702797636837746145348464054,225985960282158452068882472643519622591,31167254009724729978809091174035477695533229171177053781804052685128501014248651261948510979044964065436960892083998853447048244354197165571658042479824121028210595703854050815]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 67648853440525140689863643078688058173880467420895388281581956451220651511737601255033368437175209605666901244295324508586610609725800935731121846383115866768977093348658492724158673270873008136923613708981701557250985949357592201085552302747819091106644817610955818389557033480281085922012533177443451970785889646137947576352722752181145550388960415550482570797971948002185101523144621491185917254333820314678086224665301718999866567340888079206651261157447367522943425536785297446018217585481319870807107936421694319115502052616947474312475010735408556259808902076766723321918288126520357219861048363896014101087170549202891033968317102364963071236628348603212304583671333937176559488483596526494111520591972296546464128552440907145505519280476979842725723160489340034283105129465955535940297943776542114948746372352443219363807364165660409621851540643916790830044148350256113105059853772589220689367131647977491241633929116206349160430453990557145006796453866784778068380037241356521683732010968741898754478917691034243771294685899018048171777277765956685602577519328924093828685152108777862147658821045078058278415553310859470559666466574968260520499623320891336629402133027489531873407903066881305513247792390114510621669728237331426302751962995894536914061306576536685994446674860264708890452994674569766344540807177482728304564437230927578553973232995974009264764391070661788948564880703932901287613162814135804493575478905619775985937342306970999642837171457066569476340521608269928557206281675544809752683092458347142677325823724422183790536489521557064066112548150015263399508851091962584270933152307566917176073828027340385753785236409812447200894772851968887364225526189278193500123840011997797810391785982819626530611903886057191104142677135113986667383035313970799208329469317387324313063104550874412533951595367014067629539066623139123642819747057680226667918074332914090137746682128466911771574098379661168877548935039446134310398488520902479999472332713969950864879571392817062337417862095164197477074206546476276710638409210725472518675170260367838757669323040480039297288895565218004581110290665192092874499693546463906562026660576332559912787858671481405093906438331745810314139882978399485575551733318410501661256585341906002052194558412333830236465763848423862358905445475531643542794632950334417450704406950510028304155195628777569385092239012813601068345523612916999089297795984154084851210112982880353852424414486981649277734767075191203340388636961901199555259924909910208363139638399121934147597339400042467405293842786876173745870024570639860986770794500195640339655327749894536539670451187187250009471710968760693103377226229753619567232462047611360766057928446763299235324885492236991486967190171023180253433560032294700945856315021228095807112336724199351975599714930496888860994838678571134209267557216904732627739593411129128209663094297089212975150540136549050794103299174265469867650502320701437922382572446385)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [69726994851541248896450621998195258869327561053896658625543179633127541897083456798254269783561317907,37682762693103032200597861692251716759844969221178078108896941914503775703051976444154092970751281106826481166659498169970212,4679299420635955199345627481041078629698324900772221833191533059370135135869144485150016623114008539121135175,29141923337368409228988563007531247690115280054187694824663895560473276637046951718473,5486560503535783591158812091441884316251041364,1039013189845401777274170845720098668631923130493148435907661371680708083105575114623756578390,16054316580033238796660202711314956039883907020920037144058451486222081509955895949972239427382875,6794696453536731724640707978253142605519208626414625693091379973664394,69726994851541248896450621998195258869327561053896658625543179633127541897074994317516967379338375010,419653683752832088400871435196748187304536178938419557393197608843,38332820853849744993039380324688590245948917955323776226668685984523044553577149153988927285308955143170924523425,2069063687774126030416043117486072749797311,1607519172734408721695828337525598428316646228313092049,36749247195018736316375,69726994941171829658722348410053658173143955949144796050340987279508613416300643787209213502449823710,45676966488935803782691581119766081188373081468899,1256646908954332450016304526048438831927727354855288003823814156453185939283365594798639453640758544379877,1959755441898588720295434901283563969712390993764652971686822691189218934320788064432600723433,101243350115503580277331004639925495592351751785126377125982187,126832664813105305190108583943525594105112579471266608001325425276425663862526739956740087,1439799439718623051175046687355885449290677096873799677,39665930599473026427102020256071866374796020123616042724598542711399852454955970107626420457794798016283657259018386632159231]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 34864051444496349212047000522563164583476407095333444290062700089294009717906059746045302477356634635744184030380459880161241913472167345700526380679300478526229959887528334797703897028605331639102684803977405073981100230530636850860173672107753863406526973588994706767057605109841679685130346690029509500721098161627274171459210661184652633179023209600377884652887719121568014144802363672505507912189926642288717189934900960398271304988093177173973597034665214046780793115262111749086430372781928189967814990669335986474269848487570097990389020543760199912596672787927231324707507553736084739269870225593462619901111941566830348546535600845661005888892008673466621688901321089830415578175117285966726343740924929853698516916010709396512454965360661379617532978719749110847020194866481431695678160660683196511724093567553491425488061496524729471084014753951591747170579559996843923642076529860407192431267471423899596556067197843892954654084545645978466585352073481628196471865210532445472487207641875564525566106467321773554084701171849998940340135152166665343930921531759339377541255297830796715582323150966958206268611898562247092317519822230519896656109394951266882012056714109204778316711395527356029452052052965891542563613931794452525744312980703684282830767189296239645057306017268229796652725429231837568139223475897428559062024444400647145536410796662418804819749903646820195045172275411402862744759834494268321914527804398710013710938452803018155430178586252420100483215948709724919486721299109445898518284993864866061523001853983178665048494113808083404568202958412555301500365251345788943367750122962934380925931559268057142602903695545159246583877989136144193478747017860592535608254649668208413520022538673533959394428111298686517943245383666835714986972577953176132136235614946045715735657404460123519216301147806209911041980370403131841806603629488984588212379665776401828240141005432859050255913545181825834988583438760066045863390294662392712059412666231065476291729920863258976905766436569652794129629533126565545013688419886755832969731830768200195445865827619092033959130145797558936394490159485833513827781403857527219229107405375520903523536376104659155868589383158944316407749749219905685342796600221022220301951748087226969527272066686180449393978794809457295585009837188817690504813194167961208927454829808101828361847083711396682292613960473025311275212657145328696965166174485180220421811407671956605980849725779969225579198700677080634495628924011077167515380997180051788041971147494711913875631155460395480212192236555357465526388065959803756053365676196512358360186382954849841788480218158512886540071947198726890002828666992089754716711427667197410748600799502493056055632258881875580488241236473486650181296485482258282303578305867264151816860484458116771398657263483046690239013199128264337901996714331938915819360662644)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [45369565993240064233883972321324843635254418207505350790703704757459356780341769071869064322113827588872295732684809436737660,69726994941174316396499085089163355142335112427576183294058659980305542887403539961898581670029242530,75913263529404964264362369082978102850770695975408372643359033627467062685659253465110805870323962503045128466645,1039014185949054176045252802404292123998641526972096304930935543913292552480082794017716285727,33716426880361239993435773699709800530349018547362681336723914535671339235167701649598638273372884121936898884357857275883840,6794327860515965385160156925556360002234611815056895955359156961816900,571203541857208882402705050102612172477919417247736332345728494075620796704447230439686369538052524159303,117294695086869232311560892440361669062061644165454,82525878739027537712364620314818739174993292126197949466059845640721266170643547090326814491884357320472592462160,8511596051213531359430007568139069686197212042711994461125876420059514391731016180564979666235753,93181836376104053193318763536425859499664867897734,38332820804573446620421382157216553782377587701379523593106291531776656233840225975563584812065717260675728355730,4242378717164615592478562587162684972939262574745771684254,117293223019910732184381796217666808562199839224224,696967412583814226732186496665067318260133,20690524044321821152705788283400614,20690524044321821152701390236823975,16054316580032935239816261730753977560702365718844794889156174174485993060445730668855296948515243,2941594590952405942802891420086,1419779519067570683032084796525666831586580780291881061830913236490030721735837669817909866238782913435529797936039916306528519926204,571203542558079628564253478175159567754395287135394169244027992384401835376813663258762355110652397793752,886073374391272416025589123998587562903936347287073241,571203542558079628565407189835119765742351878395686606984141254189674911087907016923619980081282901193213,346273142799981851092294881065049338367]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 42971550097743181055600264840899592841077289766973678030519928168807433640981784613099755407537823885126139716533818071169319005919946380539583395735099027763798962693893301097112969607294038115249921193013914184403342765089778733021637852508414677675481813186235159647643205657374496350311253679212475530209019085724590350854953369238523607650198171222379199205908582327106664973323963221292005570036960384562532211521994800860532288338897711177787927826281053769250935012098645459257949482797379918810941549759784457530639188505412459309711472119087904878206747981030963751563181115922263397673473560955247625302059647062473913534120515038062363880712601453065218449864977029905502960602296783428738086725338562147867241355033769480018752875210557731835316825581072964297582849697780222407236300869943479527272922287375161458775540472128072682639540036279854773579599966292141201741267785019947490368567985807634176346434823564282129365205710604782495270420555032587841528785148257033215053003392936239632151370564517286273813364680342204518222991183468780294411539621463368253029925439112511320956908090940237408885099591194358966746621538117715753430153897321301760373259761623498296314015356878591058476285551715983435212797428950722720125763282522884385916434085870009162669519459220417535137109774146620948298482861413432398091215675223402403493861871983792790488540539257727964202268767949969180619166654316659739847132712533088323020894764181435410657193811274112890340246867692563630892477536532382118466097145597051713434034083369224369630659818055422626957853335849454279463685835587227263536005420622743359423581763722135702310368001182115010842538595494703763985759895444411463007758073372894047755814369009743910417464206974413395132018252915293478521212838780958696544683636529457016144856130417316778005961467269466099663445678273425171283491244621393112389766167284852511233029352394605387303400596739797960528088222297987452694096343200817172752849346120619270518078105472424208132696144140806233737887495425233173238952674389267545630770471124313840422821041898858053012209469879685713690179517825178823560026169712843539796290601955194710754622684259018653037619149284851303749635565343489093476674286923724265522710638396871633211337434591075990048502033581858160027173739394949462641612394931225410753186225701305095122270478879401831807028250854810109302488179874269699591404142704883047111636651407502349823782243083661394212333084209950746462991266612674959357852201276369795129271325729892608183071065145095714836847681083284074147650885247435805802874184198387246868933349992511999214818108573858734242913222979168615762835740308415206736668979391737231169714115059842687523862221925483597850489432374924623176897224664251204199528957689622431168828527545163695923718822419642350300705977847771150467060)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [16714428880702844391774112766702221,5239117005438442422299541385870,3179279078495198955583523271312,3065329346290153855677305642511698228637158151642429895380,250675682372705296544641478431593595848578620442953267136924106086881254665336212867363622,84329559442597842365629277550692211761394521800365265066588757488823631527419742366038771076137507455217877725992,127962678995865865723971985551228651658275310817327782423234422477600936781857636782501386757738148649,272548616070430598509521764808730941298792504420557143071212515278280953837737724030300970,37682762693105587469976367263214967174513173423124886952259673312476845807722555726198074021448564468632307420462138454553389,4679299420635888449750755681101857368493787685560477834659767883766142562773567319148487523935100710395917104,571203542558079628564253478186919922970033990063448609816958271545200131800000229832619393698627156292404,314022468434725911711653903797319693291432307788916485891150362428224577499952344970103749566296403749620839901934434,11374735885756430858115623083939831256228836195,238730635979722008403874318036347926930612946348098976536552487714934593311673365618570157,126832664776050026830350248249087980909160410907035410898980733490360394002428913747833774,314022468434725911712288139031575327942254088755109843199917842280639040959596833704750434693698294941794175964787653,21073691127130314086378191596459452678422048104991249940844970377583637166824326311060221245234393787096666577836127513850861,172635677713451532995610158999125580668325149196828068017299192336503756235621267820643164028426452543373654262869499551942816767]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 930060057839067428693371377555069804151399059436650097363442659957441674081653769367793320792462758691531896930688121839584753022042006834626463663642311958669551098012052730663212034758950695475949318221779998338956882149628144101320809220091705186189794925702662326953062383919341289646910874736514188141880678363249621719284128897790752275857334328771184261152162642582278970542367196746322524057881265041507573530489979923999580763813084459925103983268085630623663786004403829064802945337647786179998099248345224632964343207375086633738604373626143503298274265266588288113814496860993350638019593484394123740045679047958781920864078232869944647918703475426789550117677058948373981589708104108757032434564316369442367287800326502423963474177012492348076809580791854123437731998327544328645466546717711290731422322794998386527601602506271935796756038531741754195616001205378807510075393095124999998478430411091276116577049467958049525757048068969663636768802115551268215884866428834086026724119559336594534764481819925853187745447651284071055192455537074317216632378363649832904868242937293710299137183390591645235508514573357965985719308059971073585330129482322773543482694163468152659863783930480037267693274726989101001560386185803879212811513735925102445666956490304566011972290655223340568347575271402951430790016951260040015183232210813447424250713750185815483258006819566759709695678280219878136323422792737072592610928010065285780288742305998448667288101105881445334278595497448872848123982444237089429510901217603582636500955800375317622444140918345780260969134916411104742153180200157969437090237419918575308262334521840557520178372580013706591978186600988249404007254761988747681243799181270275442026575999168192443173185605886153857417373688158450123791250749351358454247291103333156166159830419283603652350157146054813585563335667049795954853566035674009054886249058791852661860960133456576503025830595781583382241183307720507866952560337081258334880268256216790383917211412992260593371457004152903385380871164361324382747585918782716087958301356725672735998110168899827059953801013272178444950989441718335541133065549559802798800810161114414579799971041141669868176036124745092910896821336700436772165165885838990858494577433406644708960466008694124213264991518479407331215586118898318182138001893154592458131653712153721546389589030734333828041341009835782279491499087644370526478584998665532333191510601178094664418331089470301233715113079003691050197468480551880412081782759363927047096805710852766053872517126965534485962596258644402437488663652067077307455821240363589026224042572310275011865575905839695664913091257603084773561591087675248612718326735948585443016133964314091707223053823588092732452989405808305769371944471602723407284719631947979393353293023144862047113488743856672110113167390015496)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [4679299420635955203420695233679603935272218892118137202602405940539888077778484222885759170548343669548201177,69726994941171829658722348411489248409427977302667066628046664006982437963867212603936341324174832979,374185711217059796835608598939416287567328162147841373,69726994937097757706194204751634967429142429974571946886708717048554153790425223101576275120582374779,314022468416377922783933694581467560273559086598389514121234886215368610159573861584390895161243487204025431167710708,299840907742628535470798325,1548294563110025925161968065519011716300551541701696940366212821370770757095729942736857576959]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2508265648918144783021471920103686416883495488906111952519102033193499415318100871593825829585420896232029993579703973506495117147145359097511777097516304612101925659328774436923036360289932697820895270389894712132341175441977791627116387666200489016699888216582906123537038125472391937273399888532066028263756759377433520694805738469004369826848259664536022642041240734392849613081127578697468341570987052921000036427548794664875685993397569797331868912143941864208279458904090953553345072220009129589277204445012990531856509463326946215124708663889234163329178229019713252693976457666321069321784938721712838440786207383223418624966752144445088945290961915705842310918793668962881813544585191702793335022269387347233357157069975174852489240506271356059021588357198454774489515716560584726901762584592273390192159482387267205366752209121407083894731030617789371877013885160541856387752403026161184041464255212242514459865239130300062172661272160446114598295027140260583616773800444762198647965505234598976712577688143583002322554530912530130428732670689690158760075118231680306768979255205073777804187481866102592567616463548544077985378485753727882930069549213174789449387159170923517655957802593264851532852062304742315444953464283510953202987453053291186922122016913762723345913189735319292945098778733501900472113101295343867374634476889053443104960304492157883883578521872641342605871397405229817458165927483365451468339592976237980595435842409376031458980528551267036917934992529103603804003485654391529210214648683552057976299331271899171027164580190239168112426908556944444591495141584660694974426001913316419120858089148261933870855560106359245618864513619305284933058504139486793957774266071201785024613960653118161437166878573303880151319917882295572371842991623692965175003506045499932077259612743804421794076271227788187208033138308140842687616141037397843812040315368834831839283876959334467710501295626164550521709133934543616197629665899876854439665948164089507945922024674625502049709909184771077457945471255072463618968938710439016827149048511165591919527500869430512935588073955582440598100005530384639039384482552492351662270783467100065134825391286659428155971921153097892831037589162276267998076085258536950795698942008228911277567048697913156592684667977938775791420300268786727309772945207304709076743230492543811565861078514970849050119693655845171443952886612055820036801765297479359036336464754499141387481037969939261980900455101463027776647451638639291021399439439503816294592393502919057733308626331582744998964117329179087210282955694493519569985174356704203677965198626503733475538351999670646730714870158659881270090321057249738834047656159491505938192129500215493449807831101789729423476144370768654692363884662038253333)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [117293223019939310667490138593108784160217434797588,272548616055585690045659428279827346576475929521687278376401738215960063305416994330326561,8511596051213531566933956045485739440377006184441082437092620310236800537491540274582066429015588,334986226650931677965469249056102168136,1039013189845401777274170845720101280053370610682616511363916908858700952984335751169796322892,72154714695739129346548160806072401924342274073799044809012507512978042753277037510976487079734440695979582240372,15219946644126633295724647357261548823153855253461558151133681558884484010762468035847837614421621,1256646917031049735329501499623191324649784553735416587291544252936865227059003564817176754201045842343542,25962128094038233149460105430840966,6275760369028142546791535214066858824369807352644373015317726193445577415671931930991598786230364730432796297,763346335414511201526740116314266026544425800608265871,8511596062155553623771042984231886061776396257230617060329671413474365053138662802545007162144446,38332820853851932410646308110980818546880582993967851250698355147736388196679822532839184959922693039746082518733,308709834717674203329665076411538573311477360758381891752491658772917487345867719115418539989307229875266758050204342149184042724,4679299420636222218096473158078728581596004620580912971243207380764435947207068206344844331547292959687390986,571203542257706451637875497850119995539940723947443286360553618959474229210030316323224453977864017131328,126832664939091621629812089884207449929028842267858871648182672332816378500339018020501316,51227256344425341999727518704022472462767910121996220506748745,4679301660928077486942497386391942358064040044880945185642005676618800872309481200695825708136635288432785307,3683345481733777617306004172308546890897943549329711192296845006449712324711888796,16020941782598006723227820967190456132113120084621081910254475867926313031527790825918114411657129,571203542291101620430006744747429216162697075799002124048166055306894000132407291042568842230662896400328,1039013191181105265158170918815272592713561313317467108521040844514921874073010764903032043496,766335836255271984840568189924797828217555644217604073,21073701216509832792188537596405473985780035417331784010601737888299864579198236845956962227293936496595659416348165234866175]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1148270682275951159880815396428606784299283059205227968462847458646285332056777559041346733665246692142494211786953025679423642055106522995795530832805231275669020601477415216392965561528081583536899839182167740962338097081693177673897508938821289528039612840430180792637695807140455609906949438807194601500502463950248842501643768465458635983706849108449893379566438638075263990186840046999804591790687297130330691962088263769846715221303465671309304068939967867841472556263754929031051716370754186560707328462840630068891798299078862808510979461033984233654964754525716236999087686458701677218960574443446867557967888823136328863242231810611538091607759899903769466753920066199092148418137642838955701695824820176302836928725391427437127820238648686952936059029399702895138702276927772685922294530727075442204751228334311775558517982881114515393285582006798470322193353910975183122671256699848770113619412870648943075016196387530942147509373125814072388947598174196056680727535696608289697362452540725981166467793141470909664133955414523427351431685862602200547332815939148961160169261793561025425797710957311189325911162234185929490942801345576175577350978411390614471319424190746254093241734276660324123517894541837348393469579942808097709955643083079446212283377983182894513491131287762873647110098981997243918209067744806759507124718056371128345633585437000626541206705227211469175609892924216300032425542235228863931550326119224849489821312540107185452718730731286231966261107089855527016216946675349700083041777306483889932567169382864960633620786134680895270168603114164857924284860361997997268879943362529855615308039776644477430352119967069766734999975605609399761773051118366548467909429933201403638718570106837296623011822706778995080001639484736239280285722683280891025061968905945191456531354235244241545819254664577014923898026019916015314867969377899037939936812316151334116200084052918073106120014466574697559590383118736615851404165961569133512980453799148069131033497719355419898241862612812268893917795991701611563633263093740865757145630455109145940788426273789186497316849801565215849386953391588104181760465467236403563432273518450128744111769875007024415537288970299249861750510962531359520613817956156976261445473597223307174946085435181889564295888268868206130473236399444659208661482268066160302638025613211220066097701488372918763726866337889707551427626477123317023439997340203579660443882669788815492457426473261120083959749361148319938558337569126532607925288781790267848155914626708371309689497816871099842265548292532409829764001150075797464478679109394669545686805529790729149352836412979207231709503883154233821382689570944879473478005312767648798697185784642209677442002148607757210472736290928351953928822120345926340385895905023314200109686574606040441602718547961803563411800951843915706876200486088924)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [571203542558136669054432302526702956931823838257834303571654829519985754208035000176850428032500354889740,573444380992459056695314407456201264490039617675926526923991324711227489539505193168117458045279729694829,111660425666707599472077863522310862985,571203542558136669054432302526702956999226997742949622293933846231982322002186966260086783266220205521052,616653585807895636866553899148732839737697616410032296,127330231023942466093919006184500605171379569297107909228112472719413629420479601726535930,571203542558136669054432302526702956931823838257834303571654829519985754208035000176850319939512228231560,21073691127132418508981724476981338076259351147576277198673660484090773598351212235297405827838034256528711943689169245682115,3804390025555687015400825427702882775399317916043612289389843736736898358433174908065402483935625730473782401805608147863983555919218340483951993265843916064390751606389247]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 9755615716150905253576723651796678729265457510723693116971499730233214615688923362690929765688183478346529658213157394095433561590101223537710748844967866984496433488468864499294001285162304774420634450393797851963337390792593499712027999258099091018684665762957854066955121013547636556671494266466752001496086381782762739836145504696465241410407695826512535445481954566407559043603932803787439669723036104778361120347226868453673858976581625762837502582616554597021519128837434426612535110234719668426452554373858213008162988682998793937895508291944337471273222546685684272771511248108713566205434928790959220499273508041570499920543248527786150274651003107795604289787677420442128172463649455614661298265164315482337441309752224835216120951538273852876902949679899147179692861095909392674458233767538348763850651255210574621450612539263589272653828415062621408823999410613931828966556387126129714098373180490574064608940187503165069042113439079406237606260075655438097915524959676011155638119996696689013796632664688187311336370961445536630593894467096584859216342195553382046158916001381565383847186772483515435786994393555328407313150460310072841430813033723462147027263656817909332708127151451063716716933278869761366388805683060964509874210551308274348857132563258746100547067164905688808064257648489505841998516170562488380820659507861890426460103686904372804974471561803107228676942979812738603514693808297903539106527563604188034916517137186618417527672304038109581137708331829469020947209024325220084339874638234584301908282168676545485299080490296944626231381309103203266697574267982227048367953059045987857734221651402589891122101589878410661228129883989676421659824381195210725346827086678174678737229148221409869915157756346276861084941027698965280555040320054736961959430093997111610261965798477462656774193216510000791681399076564120549300093152125749240065921146089100880122845629705838146741574457693549379816785607606449060812319649434791450102297904090652309567923840165152868998212551034356502738655823351408823944368947896755300982414266163890117981989746260593067396891598400346806058277943990323759610085318216975207007838242370782368651528704779208813206446073428964949023367804041671967749540330441434301223206529908632708607380585546006242435174922199997504773452400006108997146928992981069340710521193558058873655770323468832833293500865527842638481514432169058104828848027320531183434429049380787242616849823629894579263925741992817668449337297631046071642826372201694856493765819665724853220327939681728023358393851223104834332793907470775439538155911179954505665098965153007821947739898164711992955937726425936662765065555773482217498759691347968199519040374318545260485411716425146430225942016692719582232965701398626497171612415333887610993810476576)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [8511596051213531566957479516386368044822287010728583386580254241517099323248882866170651063433966,34401432907372293297381548335840042,1039013191181038564391420559405509684979419106624403541086252039332099634819792851157722970929,1043089252548136682241384498607472562230834431230057823498724451351182834883082404746565794611,957920069617787638270587824236946767509077626525891477,1039013191181001509110962589333461005742907511477323881945060204004210062541474664631918246822,571203542257706451638786331403632215408477445966969038120072669389748941072606364653172890796430358821861,314022468434755030581420896643031781152605377806046590720599155170179081588173887553272581741273188559602576923933695]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1910814019253055891377457405052477822667060942818207423927465514853518596034449322360860899362183212214592296845119312886688398168456144237658034754053064340239951093189849669896743186435857194382271866300605856790409883180870993550693981182977386228926706434905061753920422131797167365830685133707722398895670643307105967922987840647172537649086190308196220458683735845962265894815647184017292520969290366520293334244886570340812697111533069902901453784898690889126224431567121316921769079960143278457474717695380536333097498492828202807764418601009329716824843686884497165867642005053256956704787427400909572506602492009383174642430203446342672415314448802502029362853271161226547761820599191766648659534302411256642814389853938858388573608801353519203540037754087241217794051247533309945070653004537630813088057908652746698681437484169584035136418668598172012287956700087496392400477730796316634933241634801903496748441559548324974760508628532733950474786012388110509256622352918219312434561554074358747328002527518357075423546937305383339775574547532883325579632220991644105413374270662425880390844693802508852709656076493791736836080136024012075129763081140209006775942253524766648934043882836675554731495018677822601146142375075982179506365098913944839234766082567357763095859300355940941060973483210279099393404367372239203517526778489791609332965210744812309255233960809512353422128486726025879760869784038215270282711635254322145647087928919524699627240864148542916206183186618622367561728475902365528385888110232302159553945899435182256290876174502200600478077113333247674573195577244861190868548048447334831276700400604829487428566363008418283924615487670207398984421066940555348194952325479764231325170400503090839790156196115830603169430821301380940484676735165252914331564291818993230057197768392744316068426004262461617170708282138071246737913483898021772157224013058996840471449400766219749970232836887445702826684084249347464103267900074632431335909337158230574123338759050743842186326937228496751773064207989968429763832250749107650372484827821720917100431945777046910658805220669091661200141005961841799260544215769920123639774745307805123457698402902648892550976606041778365702725438379524689863492050611956329858144669400349305288480238510264641941126295960689654449904442101631928449811737441619721359232827261558876091302084994666221126518097497819104717601843306138213321902837909699894330960832486504060903837568983383473664484494778776656478282633421743168038572449700072583565421109923602770664130039084896186873004665816200898519380262365784989358573017893383414907988526397474092230150887470492779268027441083534839587107307326963521647527502734247305865623559364058870393020575947584705455545392277)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [150108592584285406841629918290788662069440056493733354443084264160560010228119721561187277946816642056,82376122453397850637063632436637881098062686698028442796983133825662378989284709850495843351546822051561468410890,126832664939087098280146798806624534690011788274027836765109029185950038561308448066223141,126832664939099763261086578800546101302092919634691534585217909483964309763730848197229809,131243555083036405024639459694142076035843706894383297418214534490916198339538552234156650174743690526,126832664939087098280146811974276652926038559521477381987115872550032324783908697241927048,126832664939087098280146798806624534651098576340054561450775224835213234863007763007651316,571203541823825927373393985513511371783758636676055739007117594854911441629925474486503369725729258946037,804561777619170609596928743006437965222568448480967275697560260411522876035510829964852534373298408464998752828830637500492944706488565009653877663951568383]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 23199184363644282202481540365588659611270590920723816838280959885724442354119434376647847947929416554418097238526982989061355749265648237172088731888172544935916435236224735016663943847130169780305949260822858724035155950598540840003267108359680127738379294966803402693489337835646357066542208506640360449495791626301201478306610184849065246338665068726991618384985823784081318085914026670603408772002230145094399376276465989092735034466924954857972741236980258674774555548485689677017269725441491100177132620820479817255854628372857696217080445759869014291228437724857470063766671108496332499345736475501498057520886436743654261757650431253611794232758556233262487214237507403053900673948959133279284284197389005099250689916861586167929165168313513327615800814460257644383489203554769958208654584692251867436181266800586178857824094126281329057913731376005855809219288477520562829127133254885879786302816536414305301175022537185626837484837506403797082054224119066015111639171542341232591439484843577954804752876653622724222379478375292656317292049987204065720532043811669909671406532164531089401911568307549206805222016712353241041441647051151325608737243598126671468739028420255979122630214878558426516525657195070877992721225567625041358779432686680390804705107751056133720016236536759104088392945769398027206858645508572892950315601477332295308348230351708436031190712068295935199494854924590533010057857898604597011260139009991778341212063688984648142241725863167779652469234257473152333533755236745534385956767408211402305844603140871226404303708045574288236733489549292824142790204820792213125002077415469243983010555586126962379021337073199181860465724962860238123995024617252600926404732013491743321771471986100010529627433852278439499604591822800745906109366828719053691588034538373776422843802597146149413103350474789929680711165056895431998547716651353840308045266639862055726944764976714219842573118897081458702674077128203064588221691667825230151165948885626352482602276413652116751171673107436651996628832045603915245080458456368649291261858031461376951454413363667564066331357198139818868551538165638898721974299154987964712203245073553635466161115910251130245661151161110808014913092203545683832115937071344814507723549357785613546300273619600869210156690842272803608689104319120642772712396241402508081806987866623580760114394209844016963888011224708233870313520651572382681419222589201683462353984178112246620060130067924127620433132685533835658252504054125113912029771632502345648477382945620887077838292239792345022718064175781276490094432805617470488409240540688842837454393095554165923176433293646502138156075194273902940962370608114954125413231052122579142081448957709666103180714335937798799605515820456505387912272)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [15482503044322155551775732276199284015026681682135566583346585062892240583863251877409,3016268536164266604342102009509224348615480805237666954787,285800165773683075890510620397005127205,15482503036180524277276937285479449131603313161202520786543732903867879208306859949606,22534529354037726375419986547481417131652260333973891909370750341398181535259778019305514907239329798098990268311825949097672718621458222,8511596051213531566933955272490148599833861991748425862060325116949434616435110407337524192198573,36195386763327077147110217056436810692583296264264456452730481364671064050906059859677803003143349199848920838921352590737357,8511596051213531566941193603202779445836082365784594413490041361603959808401795097542669732265982,6686593395580871291005168267712620639497004180581459296832191069732863]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 369476599441257921423879836658665464209026113605429591362466796816136330301059865845735178357875469434192154865529062721975025903618918729239223987044373855351599828961819092535321146526227786772555764458661797712508341310791486478134122687536964407162389130245466168790678086387364040358913126430723925303138839606619663856329773842560399673810005596891140780040177841332631065281947149860592475537876351635699398531427519334274098303868739065549576755583818846532409534374393469751001327184203347565592362572347837231054182416046598980194686814615213552279352739792659308720944221273119787168999513262934624933050634955561478486906329473711999382349754248244297517197063906369275334274225001609903715190278989868760122498318380822718254621398827698745815393704125675731719503098370266575248350047169229203003985030328418817060045007593435950682648877168618036188196744944439048169401912857240478757474283151453394962172335889329141913662377883036376062911222284957305731514535575899444493302382705797843980302201634461773979868333266586183891363783166114322661780640729413440008026852428786527866954335002339170265216653929803234356233540065913569415213523621638247301269243313644157354908556917285279567507450529902989333894660509113999295830251411066435812119699185112176577280142159551508544882052380076711510222734680643694081358182991531232855574350736947635381753249820074675982921316996584970502250828136779460617663655966962193725074322774067791571014748817391832705768629173038344006167142171410279689267704099897954109014281121669767049733915162313998669469336736388325229044101715044695039130219445156787688740564356494750678214874343031628261263996163178488441390541733866657591826609234672189932758329299564986242701513743010552703502852553469382993818133804760124055396657295335747684136571573205024733654719815536599136016054892968756135962220912596974999402490644608087165099860591095119540738538242292809505444554341056867421712176404223804159370533637819594247789717157187323633695974922095364296918494342367616035922805762564524381815200121417791854407910457262202407307714895532200964090453818832217126568510120930496543561713660257049432190019601536459490251285053565667432781845398332550159201591703678330163440016878315735935052968769469132017381125958708898458067909034214079919074634267771349494001145557130212203160036210213415001290240866904807779903832893001861037428458034945902615015941639716229608596795362923708746936476319249885500573663614984726792803251534696751371564363653935696100172441926011775544626021192560846456229846512246977809696584274330625049228544066100435963733188138037941707630029634890925423540321417816479032811406277195491460520670384884981710285916833383778232323546641)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [14185327923602442474564558718524449246213115160205545829626483756326474193687828902058024283750449,24831626732742351579046388308312134783132069005437647708951224010730784370558281269309,4418382173257699847059352668022071617746976994754998681359092925775111182673012556495605110222014896998084262235151614081,126832664931676404568581093426691895681285820979900618805151657213179618529993948907290780,15219946644126633295724647357355954714232147155883662314822155017617811006301033467391120222273733,1229744545258523196975994388343227368669802369137443473091169255262229616996045449671046121549747423101127,1889953982473165165364193864826592585161180762247687756232837043377837019077132513,1747827161026359502094195381435814470271206,1104537906381506617713100182263364248012994331827323120,18418567331989838239479334831407347,616656508856359852832989874693589433106772975105392893,8367254154673771582428423298685011268640072143004104871045771081937569686190555043005731866665846369883341055,1802608756779077113044387512577,4679299415987880527041926127600507577686319504523915653374621005129505637486709557329483870617561784790892805,571203541990708072148490445908274314747239079000319566061483861232234556590472680285906359682358191440146,324943303470894115357484836568341056974171063130075692692768739697253887238171327764277340260621004234227216608185928322100871449,33103031852386599208192030580424987,69726994851541250596322967925171344178070700343787392335582560202913697534662252949525950983131644190,18912295190103539144484124035866251880176206111,44708509836058372006250652960928503103017366035725560368806335426703640485394143360789195062404409588138634165852005147459875,55662153347372906288256676469203358710088206171480057274572930352493379993,951961242420507963803309468332107613163113735554191233422825540240169096293669283158919781223549503095221,75762957182625394091390556032079520162438569132430455366606037058211084534704289853380495005327207949487524921798,620653753188988532379614850934575926174809466477296630739538668256191928845339700291815883992005612817869953784988150,16020941782596671019765267038858614754613037089624279485312938746283031367558982920262435207234047]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1682691450281669031004169245393976479914544164417393911731625477185792983332246998042611218220676176920581733429490196479129360227932336640867106928184678137346580945666636754369570515805887826498290180324435196239087713760668628093489856681598258966080876101034128413536782029030397032666967458149510445267361727978712894626438021143841464649680632453346347462107373716217633700278906237344390241150838333606585279616133874801969371336911105259381320380170726062158641576143575736112851210752660748812167875233550203312869025927073378037575246820269596754245719322315727751061628119335665507983489135506877196149712969965798084499937740871797173401965283199719483254469994578690272939797841800750527007737452295887559587296315962831714384779241863388994524209530669468445480759372172702621394258752205277301888175327624944402716207211546679310428524491332502342971343242157950192585391345961282240975381318508466547460802334881992737226187135117563553454051511021118794235228338707875317986676408821265490605079820184906852987379542170831530328351034342416872204102342826991449598167442502122006859430270403972183780165686787405303775115604884901654499451008285760823578268124388610739908446847303899766321458979293420171559881377724183855239191555268871596422753054516153275199968203128484937497743946048885587174052570066935099149216270351589538350006524284944388879983129446409426286251235314763428694943292538064194503075360909429643992721271252607293787668380818885723582910720296865070772758739896017398609436320936217069198029004827140019658231883766213436668375620349246408214834276882349428550040244891697024270892712119171069103090919904632464076939996599029398387175911220157344470830257929286310955211421070738190479146586962263774203224241311055867040803941581419543225136612399423415930753834640604246848443729179466511224830104281811969231678916443685172037389681172488931002550589804469452319363458967167774858003363689272127642883769521732490959710684717883717196468721303024029551925154283144024050688929987492517482914557322318912811194700403351547992139934481090467126884125585993374432029336277527846393209922402517090817476133026535221596508221597696586903058940928304061159928826692511459761267374406168620864561642788919243826220405487761605551963368089543339638546171040569095445605828535093014568303271743132179559879682036699490330689642219835145848450976555774714253854803870041943107471545788207967044678632061328710920337224853963653556160489360572996781852105871135912679165176201248500048259479374962856466439195787893177003354746465334750061222883567826235245959849457626682734252168268326317188911029951412616061294494752078044112817629592970973327819053862007360492164793876570778685435467617008319109302990546756890721208554751183149488520126345663172806906976905459154722122384182719787430749200083795974542113055560559304629685709)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1889953982473165165364194011952158857519643696380614754517854615650406613144158953,15482503024420169034663478751982874087417412259966826867527542218335750534824298922732,45676966701301244730879532567281760715573320336109,1039013189845401802604574032566448967460630979831895474291330539138201051065813908292475896559,3773490297352181487535102903025,2249014550538033861544410538759952921998105364635190482052290088580712189034478540517439783678,238730635979741910390135274594429614921289577995912405390870651091205737706062789814600448,4679299420635955199345627481041087676618039455045219902427138761489596243621381591086183614820892256772408068,29938936276057447151195979118985989,1955681369946038319222276886881246961742318747963354769913885985536088131672841966977888142137,1955681369946038319222276819435302550601059113681470219168440284500208275722516566702714635245,6590842699898034041225554098889190862049922753544131603473451840378415940143524415568173119953547090408681355328021418314005146819499813836466301359644842509311]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 27304882227110104715838890461820899456639858485085080147474105659187625456461832934051357099513625494843411821214673427492995796926894493591620771631919435197473009310426652129061697952915223660001473692281396286067228646462189442049361852254717572600508607486915866730822093246786290972089047528433286915211299041393247335808545827186391284318453764967924125532229349879257876321942671555405253150044904312561563024436244578311504916175304853058048389866978371709194442736464084130929325624649245050530819945407366115642841253444705100557383511159874522997415031495841544390881572707169173680030469630784155672523083152193468604761777856533520050303921666620469694882186539441671944027125382787176067100230453170094279258633384875552721265296440821345793222847690212423685680493248976466179249972914878772634143801160169258106385464072669327909182644121264157951764189886086413177513680018432522017327721664754046120261962134994846827869245319255701827491771588136475206427477749423149130706386283398821227092178937997894012065925613559231441581022312511180762132235276665285408144912808919303625866684248223171622300397642348832204481812002336697209247734489355278282964922438787796565163248834205532735543543125904501179671147469658256280410510759493129924613976700737474367340150807885111345006848932073960750042739853109352771642975289860476256133322645652161322148010980446045807238285654472163788859926501720896113264218331016996192399955021115371879775903490116582492592400481081435720300927401466695660357276430792206054794806800536112363585727284489804931584920648744418659269796764793747354154454096091903656901932473545000570377789345219539966460790191464647454331680671188097675762821557228610331173244554982786298804115994921918017003994677835742442386361947005457078382487128523259903102488967308441919725008002308448771572688370401023389865860060412173806198595255798665439802005322138750416271975412191890701612399900677253419644101347586699512092008390351134299377024036423390824346417125269552615633068265109087579564123418051952128790658728661333040830549234067687415392756416440658985348286562277452690452851195053899462346929350133083957624117055097916356322457996174349837100928611799456314728685953282186255667926183385490723893529437513164022014711551280190353833389751382846082035308808925668418472783249913798820266700530670008469408578642749401926200398939652333629021251483281480962231709954732765936433466759443036700069178159430884658306037410554719736220485935019544329591397847143357076413292692265270544539406011877908732443093442226445588331658678463880912414178152652472266582209484051948681033070395430903404697260633632488297453977571742094842565717734027983378652892107334151230508394775946281147103151951676404756090851336766025606368280)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1889953982473165165364193864826592585161180762246632843147640239906363777961018741,238730635979741005764438088309973455883913598690128936265601818069556039090658509645268392,16020941782597945911068892257331193214758865421873911921464930842696877484707843304662740265715198,33512928344876299638558992177790517633320886578896949833871497683828026992100645619199]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 8868687284293640583396337932550767520717974637313590545677816747455017347967976134249178718986124601595936938851561224433807237264006957699819756490542895611312440636274393643700425546285044198048174794359926099323835147614352693503598783256864599402812822264783560537375209127554563134068868525458029652153420825688167607037745781816106842332089715950568999835570853197430658148281216783851579365324228847158551574148673462929017936027426778325075388464077989081325045350850533717896234806856302471124062080237127213973640525651209422623795008589201364725398702270245480559099506789984796595393949456005796076469059979849273973749429534226586040697071542551429245871369480957603051054852472059578180100077601832904113163398165307035630418792093515733537944922059413342156060360349874711752667174448919919373721594922071714178288092547428214049179517602913392330752440510053177267175888832667661395142331678165491732483038643905797451062201782346000218087189382966619181872002378339888534349513926110851642035252076069241573457534398759679582974770906667072814677212099640351890491630778417721569610997719751418020897481642148518770165482904974549400320229621003499316227541150382045978302476346460677488448777150807865875350826595529413338337250842660641815122376933846922714900068844784394792162488868720602086458315859753157989131507379457754861171111761957133985025850575866568475492908054655688381863180472205233998326014245454877647020528274442359869052674169884091223652995319803733955157021741758157654864421231356864869541873568630597641465174949041415708280336321094448169966416485872889715223161352493347294028275168223851664683981603264789032805892222028342128428811601300517194737141317636700951440497767078910037733965636838438050614024096269308959819158598815461094953069880130528909206807787972995215435379198648853301549722338819901059472375639271952943471085611666817723070249477035222815327525721836700364534994228753411777885689266713699135653670486943248974293800631633608300236465458961462050676833780363419358405325657776348979546192362731978564048279682809850340074352916716594506233089673203987133926929949557335208224547558973061309637337139781686321453716331280695608485047973518531882414572335738589296830807712907601257013438328574391032788239078177933683274796482290481309276913308271020683188970856367985853521795850849935394321795507274894191159068926905627213057805992946225678585134267293876889582119394444330294150285051117466650266503447139589403120826738360722065351221015660844129042196249470005516326707702458092097492209653299465371005766489639436034140162917171742189045032247738719942910201994523768352903382915821693335229966183858819221128943868763123973435744428032262477454900)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [238730635979741005764438088309973774648980448028144006534044894296519030115576100316890689,1132574708316795968929658889488231364576930,9188854482892488586368430614302386857422833425,238730635979722008403618142589225986122306369794986871198290236450937846119881602731460540,238730635979722008403618142589225986122311119942928030046429290025788135776333024567871432,238730635979722008403618160690780771698301551759876675905707970092448734199868106658138102,20717166313530876507555146539592037747773354091232984881162190097165194910324116213346195828801265447805710042921211960347133144675731455]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 2163452838596821732121194219081250927201526176765125610174428085594898056420585253410304142653241938119066441682533871186776145528547133005397924133490004090535449300052159459925370295167577385811481436260411469050208007986000973155958609932411107476038999680883283528485387242747481235019086659522631506744627724195516503911832268155211424001920102786313920499518625020003089182792150160026922685395968443847974093601942318676316303792687602795785655405719912428493384613490263183025218440257802086272306260073495314066920682246355567187542789871055489481519994063080326200137370419834917500917597410941146910968380704786942307881948297614085546815497997533210221756263305319880965829224792526424549226719881853856334007743132807985597646422753866856689377931040843330695864624724983347453863472201527473030151789021993431781517234567481238280715411180936168033901984612083500585921829716557591590998650959105713223485956567798361969508058035449265930506051656852995794579089717227593031457517949725373020586965573698461453432657449537772805532273790712663744967426619359581784243759043097384297383034052588001763061392765698604847534846195997975279113392143529444125799557972940502009371893399388273561127418426200142050339885211640934323700083375957486578687186232666000369890702194792989622468259344961272294552900612961347330224424507495455471007068974366331273901876346889257435560580982514751840204367281198033082553907823312433153835635706518589483270668836279915230294810526439829134488162326865814358785697909728988850523891945077125093987062203850456518707180539142903422539869085692449457159944166716719770316962651940603153766954210762145086011197074779563918627156375062028874838001954430603474716543265400172971260199586964952843594317252811275394854190319308641573657694645295916611974668244159780211202413631261592407534195004178592211862300745815747620202162101756137389767120667065451617637666451014541860169766755724245061267803942811558804957449128754899975581277349834277340338545742661418255583088892551025620668777991872131790001105028605147303931102447250906182220751934193330935607015005848972058307633833534310503954607650852320514390975806620266504579354276002491299193961570580796406796413796026386420833350617732512968356263008503543940073639490070321662796858249853542930866991802980744295200883932811211670964257122182158476132422830947388256592661653464704575467428942945515014975738205208057402220798011602867094282676510661923320487956830255775936980520692032932824763389249877753655733754714273698262173517828730136277607132578567911310424500466835754594414135895502017733999764828849893752799445043698956451982226784535517588524914644403170440775099046553542422855353125567172188570010206834622977983673141288)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [230707273251118794600121321389964915180808198516434673235795927722944796674223,10794834846150292915297037800674564365531334845,15482503037085702141150657507712705056342817482138388477304238802701630104466279188672,38944752137747086360564987235190987,34401264523347696187571032771709134,334986226591490001536878400371842369743,22581427135289880758485,319035490661869588767247785635882059991,204715715834702797636837746147764390104,8511596051213531359418247212923430983269157560224657520570301851817047885419594396745552267167964,1039013189845401777272735255483817258699848336816264416472958288655516941103458377753337907426,8511596051213531359418247212923430983269157560224657520564856004718317085086979297617482004678883,8511596051213531359418247212923430983269157560224657520564852016872030833384260992562778091931877,1889953982473165119286450600166444970814347565877615900128840641012166261544700137,15482503024420168926823689472056926192184266429529848683600164155162938064699463420145,15482503024420168657215995277763922215303340713420756330548454615865438221990268881138,8511596051213531359418247213098680510034788779843449314139647923539483591705556722370568123435252,669741501052793603087434263608826733381881,40891863459700450932555125316405498,1366734840804053956537292051786639048034555,33103031852387927499872723498977533,4337686864567337165236496823453303617707334524391447791240768381249107850501660789125659418638432638863236702773891909887,1889953982473165152200157553382510520279890235921810714655967690581767706355288320,1889953982473165152200157553382510520279890235921810714655967690581767706355288324,1043089252548032926193292961337027029477972772856375206470386046907974604750686035209699313926,126832664939087098280038962314580829045261257035555408519692857955997603065248741838670093,126832664939087098280038975478617287614909594275308868978496897817884528133887648627542286,1039013191181001509110079260165825278059590778240482072088688448668108205546844989965469862159,8511596051213531359418247212923435920184637657558159348263747167028722613347932545896120590649619,8511596051213531359418247212923435920184637657558159348263747167028722623019782058858103640803605,17889930439027467341835579524425482777056350223077437279168282537924962204991866948286958698350870,2187903471248014106673950407542038821880739438627170167157059346936118859321348674208479168791,8511596051213531359418247212923435920184637657558159348263747166785294092485779061987310678690072,1039013189845401777272735255483817258699848334988361513747474019218557873761099279529395996954,1039013189845401777272735255483817861350663776557392498567351949040758699224828507178219456796,571203541823825910958934271330457572269596170104031650955079287764515885168522283266919019050254339262750,8511596051213531359418247212923430983269157560224657520619305836372709405641925857697339539573023,571203541823825910958934271330457572269596170104031641974151101874465850551380452129138486922050569095456,126832664776050021639738190366676911462383830579180065975035481680907785844741867672029474,15482503024420169142503265420585433266085472608045350698118843519908193628268861180196,1039013189845401777272735255483817258699848340104643100467490665930006255260615864816062548263,334986226591504509679947590439213484335,1889953982473165173591716651432622795936026675033385387873199884739804895700437296,8511596051213531618811526453102005491197167662050507968123299667318857857876803906638351834401073,8511596051213531618811526453102005491197216713880437089581523840348312817382470203311661101730098,1039013189845401808936622574987639123324056844091362984870294557743838983776045745697248626996,8511596051213531359418247213098680510034788779841621545063176352287579648428886455264115182127413,126832664776050021971264666055981730995540728191028374802815710021095378789207932187822390,126832664776050023848580133694575052313164871267609200561084370943640585888674400008522039,8511596051213531618811526453102005491197167659057352614869610490837711320473856282383001986386232,100622044936072746113715187389685731651134292356263738387113359312422929537907999067921295748987210042,10128663332593148164692539407391886722384752347934788339692110076150246493771917851244632289614292446152345920,15482503044323701569956852139357303135521758320041924063986605905871846564346927892801,1025872818912342911170730184638487790861227699006407578667308846488822330965302639978036603220164991895875,1043089252548136685859887287329554439826015101734354942696698460729861734525128740615586171206,127330231023942466756486655469564114100430584310016694068595149377395223922857853063383367,127330231023942465541752308869278748221712251183829391921587699151201104371420693541275976,126832664879801548590533070257712362115180545233790467544324016698589302739517433213733195,8511596062155614376648040286518090971333530272261611705159472793897690381713812435353256646003020,1039013191181105268777115446247037675352030461382698816781564922053769158576573905186351860045,1043089252548136684955261590164667770679819289520574733258731426490237025868634031164865235278,1889953984019183346484458855436492443223591094062463424524098325331567020712511824,5122600516453381915376761631041851074037276314883021839725843607538005,571203542558136668059785829706227034977354552964217791460162455460301282696176006795303346861560431757722,126832664939099763261086577155041543980886877479722352026812491416034444888055912232765919,126832664939099763261086577156849790645388360148830798317307423573446749568637680106981876,126832664939099763261086577155041543980886877479722352027299497032326197358280461812615671,19898624309063819509333270656506427841509004379845521049482993289488674939119458142568682370800896825241120259551881333180291876108454395,3833399057551554215241515956050283151362999200852380877397261623829282722625357146775137292472375652654978308864682871295]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 3524919837272241900831208644594351572390818421976314175096062647369748831735184371911385188250393238924554946461865375369170618900586014569454779871938717518134471222443376564751558427483459078690604277031130041321514084786068310790998758464006657177059168695581068644826443724504745780153918033892913879176326559231963746602509755538242508327335825080516994387218986710011419177359731115278815871226835451397590766859291164356377172717756816342415783646429330116861639362071182241376843098823093890118580965013766215241495332862794638108901264131920067334620615831283167789704465006565424563108826645015130937828893591327033218570486532752531615142012893478750938880787618211661441624922995948636748996163227649894287547711027223794563580441872911325463683265033234401525578325721390428804696360196563819798408280342927307300149594712284018523357318669686821191239889346309940009514747422707357238875893676034524200150838663165607481301052841198240806172434136103722898333084777273328701803926157440764923887624469654349846060901225922342252760871238840633940423805188004395819450852959203159887657635768619314789138111734464255526956715202904935280217960146184686269178649663386272527393113789464695747049909995333721005704737697609016385197260500355014838447473592900593928359696024416411295362164450155551577938929707487569193705931379797083081184136729265243228701750199819658391807818496890342654464611441872349645325918543270565601365424026020917419817982774689201617444344592900848744901419028539390352048685574822310047787552955542092844589376236752717842739209447845818586260038126661234203507225948763214926537615577333404072252343010206467142485456627426698542599896066758728658179001482401572355533890881551689872731739525502497547331320103308740603811978235466952682481034954265571276385750166626807053633352545684712769165938921731786551786754195788641409694776270963230343817555722177827113072175532355357692411367923818507417844869628017223646747579187642557519465675951527740038165556243743774995492584573873565974801015781073304221619520153580766538130798457012865148146806810218445684789223949317337134722895483063517037032243254144355062037654497538471994186802968167274116908489300281511896918789898818431270119031426365303860142307595566940824012039237684012741074298525957301037259780324384924701653940966209302403673437893464561261704866566196239545667955204812959990836331136166574623770447448611840437612442272585848837305087900463851975294868789390628366710541518955286899379008637070481250044799372590646307643946414964254467631961480697964690162184121532873532410910651299239173716762013184268946372807982985714322163040727117468212410477440183764722529144510374991563283651900169122602641428656577747094213778031225181275298756229291369590680586321345004909311678768280888916603636433391684290650847600608194847699006186635920861168612719657836892451411131632224547412983147667712373638920611565481920011134108183203288721862847125068684900503837805556000258225308061535768530330377059132520802341442771473710909355882623469235421653041198799525969868273744034541408644580850311780075888749965310444110962268900828835522921645188900420356307425431705626415777098023361288048193183525582345263647892340136777567711266861819893165806776788219488093385120855883004744764564206850695197770691423204055338878327842239643526922897)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [16020941782598006619471775083982784704462297431189529183224617750623775235752353707661723026180864,1889953982473165163718689307505386543006211579689282338164907326076114672789081051,1889953982473165163718689307505391293154152738537421391739757615732566094625491934,15482503044322155551774088379021371778093411378654037130215349230056671267846057216995,6794577987854740831408259008542427390480147222279642762591183089454053,1039013189845401801701825650867557596225941536454620511812316110339366912810123155221497629695]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 221169545698695033569335504906395261939254333533777522267780794857984575649322747510770837579332343714199561786717904965480579595028238147669088739801218776266796708831527794168165436755703791000401970391105822842023451587449974444530540347356677626489237334299870231181272883521352551068931420681249171802533388300372082955739242098206759790859399739319802038424159292232975675191821271631271689514765143830912573372427193548846972300048867800392579359420574669436489240470781264082071170710840445879032261091869854422212321295831315752213975554914275333216870069679512816294421611804285140351436560785325400495318418431974492760493404888487545351060401686201011106493692910899865302404446326651913809572310215473118184652235883052316970092068823825300116763061650063903038437315738360551022495483926772524863423464211325333141693382195302975451882384811026301012246355264465692762322494675996807952526361541512021034158728619787765128702536780948246700395980242783873185972974867344902471385027285338066262747182107210265469683151011815743828497500118377097904475239895962794766694652406433104642916649061987146465954431099946866497763867628942027509971646261348004305433262265683437494457995523875374246461776332809062169066565591327687131680814071933818821930025753576948331540701148206032982203302820585116457789569322090374549901779764415193496559932841989854526330385566987075540534030631490801039755909998098308368114743910457778124229746748872631166695399279311109019685768001664778256744127997392185116130442692241948880279503409002902950906743440417737625075351325394105935798075714657766581773107812098115285039664631445633044280520766800699727698097347884288684216981819520720780227585557634009948721865465084207711714280792187616714080155649278291993238292827000196160097491727297092265003502751788967529164690123833617652411872084611743062421201373241226948673946799407844368709426269758070645178832475866403080110220672450511014895401954467810521569918695929982937756162958811638201922403200966133274407022861918653446491037745646554678375426671095549705210326607852498374844785898082861172854712041649707992703388330774588685490679699441204001847901005379262948843803186208327554314494518550363223608834567475837392930005209379888562009846379575605518593381203829734590395477100943583841962466666995022430569384373584236787757432425487247510826342238085274677753254791494495062582706812906137137610528095037289125616881739129961645323742676528194411653691915273817375275009281933971356462378636909977407345918373842626882392650590780228933692353203839817343823381442484572504482601385304136248883635703569855208436839847074631091669539063117591848839051452048273301057646596952795418195030513242418624386901997)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [28162508941786961544848242403977092487817619471587077005670765079207988286]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 63 s30 19456 (Replay.Compact.unpack 63 19456 542756369423093705492488391478678524240470469013960090303141134274871534953082032305642507609052564948838426380772899063916934816358756607356412728975859397465538931577072348425144210684683500764464893738566885461915074363291010255155165815902365786780908947005317063077755909866565337599676417529204176252123602155065274927976515686805345534680)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923695490278495705214104842487687693649989560826441035737121161224 := by
  have h := step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))))))) 19518
  rw [show get s31 19518 = 61514547676923695490278495705214104842487687693649989560826441035737121161224 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923695490278495705214104842487687693649989560826441035737121161224)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923695490278495705214104842487687693649989560826441035737121161224 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923695490278495705214104842487687693649989560826441035737121161224 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b60,b61,b62,b65,b76,b77,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b49 b60 b61 b62 b65 b76 b77 b86 b112 b113 b125 b127

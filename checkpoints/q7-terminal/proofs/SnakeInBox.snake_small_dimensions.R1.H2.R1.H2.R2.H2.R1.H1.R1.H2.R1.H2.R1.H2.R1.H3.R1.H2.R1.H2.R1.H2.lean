import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 37933755179011)) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 8246941245443)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (leaf 4374791))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 18143619719177)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 41233498071043))) (.fork (.fork (leaf 24740152582149) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (leaf 4260111)) (.fork (leaf 18143082831885) (.fork (leaf 44531361898509) (leaf 18143082831881)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 31339638366229) (leaf 17044108140551))) (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 4260119))) (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 48929945346057) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 85214231765019) (leaf 85218258296859)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 18144022437905) (.fork (leaf 18143888220177) (leaf 53328528744465)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 57727112241161)))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 95111044505643))))) (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 61026049810447) (leaf 61026049777679)) (.fork (leaf 61027123585039) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (.fork (leaf 26941189365777) (leaf 62125695688749)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 98410250559539)) (.fork (leaf 31339772813363) (.fork (leaf 64324987412501) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (leaf 34638307680295) (leaf 30239992635415)) (.fork (leaf 65424633258007) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 31339772813353) (leaf 31339772813337))) (.fork (.fork (leaf 66524279136309) (leaf 31339772715033)) (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 31339638497305))))) (.fork (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 66524279021593) (.fork (leaf 772530199529286403885239795752) (leaf 4276537)))) (.fork (.fork (leaf 33539064504365) (leaf 33538661785629)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 60, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (.fork (leaf 42336097181701) (leaf 46734143692805)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 802244386511814691661852196868) (leaf 802244386511778662864833232900))))) (.fork (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 4227397) (.fork (leaf 4342085) (leaf 4391237)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 807196751205662003570263212038) (leaf 44535523123271)) (.fork (leaf 4211015) (leaf 4391239))) (.fork (.fork (leaf 40136939708425) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 4276553) (leaf 4342089))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (leaf 4309323))) (.fork (.fork (leaf 4342091) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) (.fork (.fork (.fork (leaf 61028197556239) (leaf 61028197523471)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 4211023)) (.fork (leaf 44535523156041) (.fork (leaf 62127843434573) (leaf 44535523155985)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 62127843385361))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 836910939368709852820780105746)) (.fork (leaf 4325715) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 65426781003799)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 48934106603593) (leaf 66526426882133)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 851768033450251791294591041608) (leaf 4342105)) (.fork (leaf 51133398278171) (.fork (leaf 51133398212635) (leaf 67626206978075)))) (.fork (.fork (leaf 52232909840411) (leaf 51133398294605)) (.fork (leaf 861672762837928402911926779932) (.fork (leaf 861672762837928402911926845468) (leaf 4227421)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325725) (leaf 52232641437727)) (.fork (leaf 866625127531766708720460546078) (leaf 4211039))) (.fork (.fork (leaf 4366867) (leaf 124801482793059)) (.fork (leaf 124801751228515) (.fork (leaf 876496006111077417330701516834) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (leaf 57731139264581))) (.fork (.fork (leaf 55531981545509) (leaf 881482221023039860632889884708)) (.fork (leaf 4391269) (.fork (leaf 61029942616163) (leaf 57731273482279)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 65427854876743) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 4391271) (leaf 66528037642343)) (.fork (leaf 62129454243881) (.fork (leaf 66527500755017) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 70926621089897) (leaf 61030076801099)) (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 62129722662957)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 62129856929871)) (.fork (leaf 62129856929839) (leaf 62129856897103))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438094895) (.fork (leaf 906244044492244896076461097006) (leaf 70927023743087))))) (.fork (.fork (.fork (leaf 4211055) (leaf 70926084202601)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4292977) (leaf 4334095)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 65428660183091)) (.fork (leaf 66528306159669) (leaf 66528306044981))) (.fork (.fork (leaf 66528305913909) (leaf 66528440377399)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 65428660084791))))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 926053502972486242928262037558)) (.fork (leaf 4325751) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 4227449) (leaf 4301323)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 137997233119347)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137996964552795) (leaf 4268551))) (.fork (.fork (leaf 4235779) (leaf 70927023808625)) (.fork (leaf 70926621089889) (.fork (leaf 950815326183454880137596371008) (leaf 4227457))))) (.fork (.fork (.fork (leaf 4292993) (leaf 4358529)) (.fork (leaf 4391297) (leaf 74225961426947))) (.fork (.fork (leaf 89619258433539) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4563499))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (leaf 110512261177481))) (.fork (.fork (leaf 970605442699177659059233914888) (leaf 114912455172233)) (.fork (leaf 128106594902153) (.fork (leaf 4456841) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4505999) (leaf 4571535))))) (.fork (.fork (.fork (leaf 79724190703633) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 4506001) (.fork (leaf 1000319630567095617528907464724) (leaf 4424085)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 4571541) (leaf 1005271995260933923337441165334))) (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 4407703)) (.fork (leaf 4473239) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4571547))) (.fork (.fork (leaf 88521223397525) (leaf 105014032031887)) (.fork (leaf 122608365592731) (.fork (leaf 106113677910161) (leaf 123705863954577)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123708011454621) (leaf 123708011454609))) (.fork (.fork (leaf 141302345244833) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890912811712427400822308902)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107876007) (leaf 4407719)) (.fork (leaf 4456871) (leaf 4473255))) (.fork (.fork (leaf 4506023) (leaf 4571559)) (.fork (leaf 101716168335497) (.fork (leaf 128105521160359) (leaf 1049843277800734667185862017064))))) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4506027) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (leaf 96218744414351))) (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 105015105871919) (.fork (leaf 96218475782191) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4407727) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751766697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4571573)) (.fork (leaf 101717107728439) (.fork (leaf 135802505322663) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 106115691389111) (.fork (leaf 4407735) (leaf 4473271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 75, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571575) (leaf 106115288719541)) (.fork (leaf 136901614297269) (leaf 106115288719529))) (.fork (.fork (leaf 136902151184567) (leaf 136901614297257)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136901614280873))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 141303955857593)) (.fork (leaf 105015911276699) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 106115691405495) (leaf 106115691405487)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 141304358510783) (leaf 106115691421857))))) (.fork (.fork (.fork (leaf 141300197744829) (leaf 106115691389089)) (.fork (leaf 106115557171361) (.fork (leaf 106115288670369) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 117111747289221))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 119311307448517) (.fork (leaf 4473285) (leaf 4587973)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630))) (.fork (.fork (leaf 114912858284231) (leaf 4407751)) (.fork (leaf 4473287) (.fork (leaf 4587975) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128107668906181)) (.fork (leaf 119310502109321) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 123709622460617)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835801289) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4587979) (leaf 121509793849541)))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 122609439662223)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 123710025113807) (leaf 140203773386959)))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 4587983)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 123709085573325)) (.fork (leaf 114912858316945) (leaf 123709085573321))) (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 1153833264669805403740172337234)) (.fork (leaf 4407763) (leaf 121510330785941))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)) (.fork (leaf 123709890961621) (.fork (leaf 136905641107669) (leaf 4440533)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (leaf 123709622509781))) (.fork (.fork (leaf 119311441764553) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 136904298930377)) (.fork (leaf 122610379350171) (.fork (leaf 122610245001371) (leaf 138003407790235)))) (.fork (.fork (leaf 123709890978005) (leaf 123709890977997)) (.fork (leaf 123709890928845) (.fork (leaf 123709890863261) (leaf 123710025195735)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025195727) (leaf 140202833862875)) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 140202699612367) (.fork (leaf 140202699579599) (leaf 141304358772959))))) (.fork (.fork (.fork (leaf 123710025212065) (leaf 123710025179297)) (.fork (leaf 123709890961569) (.fork (leaf 123709622460577) (leaf 1188499817268446144018875940960)))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 127008962797667) (leaf 129208120270947))))) (.fork (.fork (.fork (leaf 133606166782051) (leaf 129207851311203)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4588003) (.fork (leaf 130307766132963) (leaf 134705812644067)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 136904835915977)) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 1208304440598833874761887842408)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1208304440598833875861399470184) (leaf 1208302022488926717672722595944)) (.fork (leaf 1208304440598833875863278518376) (leaf 4424169))) (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4588009) (.fork (leaf 138004481728715) (leaf 129207851638955))))) (.fork (.fork (.fork (leaf 130307900154029) (leaf 130307497500845)) (.fork (leaf 140203773485263) (.fork (leaf 140203773485231) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 4530727) (.fork (leaf 135806129692899) (leaf 138005152948451)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134706483716307) (leaf 134706483716275)) (.fork (leaf 138005018599603) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268))))) (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)) (.fork (leaf 4473333) (.fork (leaf 4588021) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538359) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440055)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323383)) (.fork (leaf 140204310192311) (leaf 141304358969591))) (.fork (.fork (leaf 136905775554793) (leaf 136905641238745)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (leaf 140204578791643))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204310388927)) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))) (.fork (.fork (leaf 4432411) (leaf 4489727)) (.fork (leaf 4522495) (.fork (leaf 4588031) (leaf 141304358969569)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358772929)) (.fork (leaf 141303956119745) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (leaf 1400875) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1613893)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1679437))) (.fork (.fork (leaf 1695823) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525))))) (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841)))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 137998441078801) (leaf 99517546799151))) (.fork (.fork (leaf 100617461096501) (leaf 9663807499)) (.fork (leaf 11275427880) (.fork (leaf 11678081070) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 13422911560) (.fork (leaf 13825564750) (leaf 14228217940)))) (.fork (.fork (leaf 14362435670) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 138548129792016)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 19 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 1 35 0 (by decide)),⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 42 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 16912449555)) (.fork (leaf 16912638076) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14228414548) (leaf 16643981347))) (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 100066832859176) (leaf 13087604776)))))) :=
  ⟨⟨⟨⟨(jointC h 8 0 11 0 (by decide)),(jointC h 8 0 61 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 61 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 26 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (.fork (leaf 109963242962996) (leaf 113261777895476)))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩,⟨(jointC h 19 0 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 32 0 (by decide)),⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14362894422) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (leaf 136352864600136)) (.fork (leaf 138551887888456) (.fork (leaf 138552156323916) (leaf 116562057658446)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 1 42 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 136353267253326)) (.fork (leaf 138552290541646) (leaf 136353669906516))) (.fork (.fork (leaf 138552693194836) (leaf 136353804124246)) (.fork (leaf 138552827412566) (.fork (leaf 138555109113976) (leaf 2236427))))) (.fork (.fork (.fork (leaf 2236555) (leaf 2301963)) (.fork (leaf 2302091) (.fork (leaf 2433035) (leaf 2433163)))) (.fork (.fork (leaf 2482187) (leaf 3022859)) (.fork (leaf 3088395) (.fork (leaf 3481611) (leaf 3481739)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩,⟨(endpointC h 4 1 11 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678347) (leaf 3793035)) (.fork (leaf 3940491) (leaf 4137099))) (.fork (.fork (leaf 4186251) (leaf 19932512272)) (.fork (leaf 32280543248) (.fork (leaf 2236435) (leaf 2301971))))) (.fork (.fork (.fork (leaf 2433043) (leaf 2482195)) (.fork (leaf 2695187) (leaf 3022867))) (.fork (.fork (leaf 3088403) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2301987) (leaf 2302115)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 62 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 8 0 7 0 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 19 0 (by decide)),(endpointC h 8 0 22 0 (by decide))⟩,⟨(endpointC h 8 0 35 0 (by decide)),(endpointC h 8 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 59 0 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (leaf 2695203))) (.fork (.fork (leaf 3022883) (leaf 3088419)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3580067))))) (.fork (.fork (.fork (leaf 3596451) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3743779) (leaf 3940515)))) (.fork (.fork (leaf 4186275) (leaf 18322096168)) (.fork (leaf 18858967080) (.fork (leaf 24764547112) (leaf 25301418024)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 0 19 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 26 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 35 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 62 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩,⟨(endpointC h 19 0 11 0 (by decide)),⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859016238) (leaf 28522692654)) (.fork (leaf 32280789038) (leaf 33891401774))) (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 28522741812) (.fork (leaf 30670225460) (leaf 32280838196))))) (.fork (.fork (.fork (leaf 18322210870) (leaf 18859081782)) (.fork (leaf 19932823606) (.fork (leaf 22885613622) (leaf 24764661814)))) (.fork (.fork (leaf 28522758198) (leaf 28925411382)) (.fork (leaf 29328064566) (.fork (leaf 30133370934) (leaf 30670241846)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 11 0 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 41 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩,⟨(endpointC h 26 0 25 1 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31072895030) (leaf 32280854582)) (.fork (leaf 33891467318) (leaf 34294120502))) (.fork (.fork (leaf 2236483) (leaf 2302019)) (.fork (leaf 2302147) (.fork (leaf 2433091) (leaf 2433219))))) (.fork (.fork (.fork (leaf 2482243) (leaf 2695235)) (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3481667)))) (.fork (.fork (leaf 3481795) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3793091)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 38 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩,⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 26 0 62 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 1 11 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 18322358344)) (.fork (leaf 18859229256) (leaf 19932971080))) (.fork (.fork (leaf 20335624264) (leaf 24764809288)) (.fork (leaf 28522905672) (.fork (leaf 28925558856) (leaf 30133518408))))) (.fork (.fork (.fork (leaf 32281002056) (leaf 33891614792)) (.fork (leaf 34294267976) (leaf 18322407502))) (.fork (.fork (leaf 18859278414) (leaf 20738326606)) (.fork (leaf 20872544334) (.fork (leaf 25301729358) (leaf 28522954830)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩,⟨(endpointC h 35 0 19 1 (by decide)),⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩,⟨(endpointC h 35 0 62 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩,⟨(endpointC h 38 0 26 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328261198) (leaf 30133567566)) (.fork (leaf 30670438478) (leaf 32281051214))) (.fork (.fork (leaf 33891663950) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 25301778516) (leaf 28523003988))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 18322473046)) (.fork (leaf 19933085782) (.fork (leaf 18322751608) (leaf 18859622520)))) (.fork (.fork (leaf 19933364344) (leaf 22080847992)) (.fork (leaf 24765202552) (.fork (leaf 28523298936) (leaf 29328605304)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133911672) (leaf 30670782584)) (.fork (leaf 31073435768) (leaf 32281395320))) (.fork (.fork (leaf 17517478012) (leaf 18322784380)) (.fork (leaf 18859655292) (.fork (leaf 19933397116) (leaf 20201832572))))) (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 20872921212) (.fork (leaf 22080880764) (leaf 22349316220)))) (.fork (.fork (leaf 22483533948) (leaf 22886187132)) (.fork (leaf 23020404860) (.fork (leaf 24765235324) (leaf 25302106236)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩,⟨(endpointC h 59 0 38 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 1 0 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩,⟨(endpointC h 61 0 11 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩,⟨(endpointC h 61 0 26 0 (by decide)),⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 41 0 (by decide))⟩,⟨(endpointC h 61 0 42 0 (by decide)),⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26107412604) (leaf 26912718972)) (.fork (leaf 28523331708) (leaf 28925984892))) (.fork (.fork (leaf 29328638076) (leaf 29462855804)) (.fork (leaf 30133944444) (.fork (leaf 30670815356) (leaf 30939250812))))) (.fork (.fork (.fork (leaf 31073468540) (leaf 31610339452)) (.fork (leaf 32281428092) (.fork (leaf 33892040828) (leaf 34294694012)))) (.fork (.fork (leaf 46574649350) (leaf 7586487)) (.fork (leaf 7881631) (.fork (leaf 46843117578) (leaf 67116753595)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 1 1 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩,⟨(endpointC h 61 0 31 1 (by decide)),⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 42 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 59 1 (by decide)),(endpointC h 61 0 62 1 (by decide))⟩⟩⟩,⟨⟨(missingC h 2 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 3 1 (by decide) (by decide)),⟨(missingC h 4 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46977351692) (leaf 69667201725)) (.fork (leaf 8799247) (leaf 9094195))) (.fork (.fork (leaf 47380054034) (leaf 77050077891)) (.fork (leaf 9700477) (.fork (leaf 47648522262) (leaf 82016740039))))) (.fork (.fork (.fork (leaf 10306759) (leaf 10601707)) (.fork (leaf 10896655) (.fork (leaf 48185458718) (leaf 91815830223)))) (.fork (.fork (leaf 11502937) (leaf 48453926946)) (.fork (leaf 96782492371) (.fork (leaf 48588161060) (leaf 99332940501)))))) :=
  ⟨⟨⟨⟨(missingC h 5 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide) (by decide))⟩⟩,⟨⟨(missingC h 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 4 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide) (by decide)),⟨(missingC h 10 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 5 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide) (by decide)),⟨(missingC h 14 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide) (by decide)),(missingC h 16 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide)),⟨(missingC h 17 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12420553) (leaf 12715501)) (.fork (leaf 48990863402) (leaf 106715816667))) (.fork (.fork (leaf 13321783) (leaf 13616731)) (.fork (leaf 13911679) (.fork (leaf 14206627) (leaf 14501575))))) (.fork (.fork (.fork (leaf 14796523) (leaf 15091471)) (.fork (leaf 50064736314) (.fork (leaf 126179762923) (leaf 15697753)))) (.fork (.fork (leaf 50333204542) (leaf 131146425071)) (.fork (leaf 16304035) (.fork (leaf 50601672770) (leaf 136113087219)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide))⟩,⟨(missingC h 20 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide) (by decide))⟩,⟨(missingC h 28 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 10 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 30 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide) (by decide)),⟨(missingC h 32 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 12 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16910317) (leaf 50870140998)) (.fork (leaf 141079749367) (leaf 17516599))) (.fork (.fork (leaf 17811547) (leaf 18106495)) (.fork (leaf 18401443) (.fork (leaf 18696391) (leaf 18991339))))) (.fork (.fork (.fork (leaf 19286287) (leaf 19581235)) (.fork (leaf 52078248024) (.fork (leaf 162959909641) (leaf 52212482138)))) (.fork (.fork (leaf 165510357771) (leaf 20498851)) (.fork (leaf 20793799) (.fork (leaf 21088747) (leaf 21383695)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 12 (by decide) (by decide)),(missingC h 34 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 13 (by decide) (by decide))⟩,⟨(missingC h 43 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 14 (by decide)),(missingC h 44 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 15 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 15 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 15 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 15 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21678643) (leaf 21973591)) (.fork (leaf 22268539) (leaf 53286355050))) (.fork (.fork (leaf 184974304027) (leaf 53420589164)) (.fork (leaf 187524752157) (.fork (leaf 23186155) (leaf 23481103))))) (.fork (.fork (.fork (leaf 23776051) (leaf 24070999)) (.fork (leaf 24365947) (.fork (leaf 24660895) (leaf 24955843)))) (.fork (.fork (leaf 54494462076) (leaf 206988698413)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide) (by decide)),(missingC h 52 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide)),(missingC h 53 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 17 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 17 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 61 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 37933755179011)) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 8246941245443)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))))) (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (leaf 4374791))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 18143619719177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 41233498071043))) (.fork (.fork (leaf 24740152582149) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (leaf 4260111)) (.fork (leaf 18143082831885) (.fork (leaf 44531361898509) (leaf 18143082831881)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 31339638366229) (leaf 17044108140551))) (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 4260119))) (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 48929945346057) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))))) (.fork (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 85214231765019) (leaf 85218258296859)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 18144022437905) (.fork (leaf 18143888220177) (leaf 53328528744465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 57727112241161)))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))))) (.fork (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 95111044505643))))) (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 61026049810447) (leaf 61026049777679)) (.fork (leaf 61027123585039) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (.fork (leaf 26941189365777) (leaf 62125695688749)))))) (.fork (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 98410250559539)) (.fork (leaf 31339772813363) (.fork (leaf 64324987412501) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (leaf 34638307680295) (leaf 30239992635415)) (.fork (leaf 65424633258007) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582))))))) (.fork (.fork (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 31339772813353) (leaf 31339772813337))) (.fork (.fork (leaf 66524279136309) (leaf 31339772715033)) (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 31339638497305))))) (.fork (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 66524279021593) (.fork (leaf 772530199529286403885239795752) (leaf 4276537)))) (.fork (.fork (leaf 33539064504365) (leaf 33538661785629)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (.fork (leaf 42336097181701) (leaf 46734143692805)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 802244386511814691661852196868) (leaf 802244386511778662864833232900))))) (.fork (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 4227397) (.fork (leaf 4342085) (leaf 4391237)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 807196751205662003570263212038) (leaf 44535523123271)) (.fork (leaf 4211015) (leaf 4391239))) (.fork (.fork (leaf 40136939708425) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 4276553) (leaf 4342089))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)))))) (.fork (.fork (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (leaf 4309323))) (.fork (.fork (leaf 4342091) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) (.fork (.fork (.fork (leaf 61028197556239) (leaf 61028197523471)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 4211023)) (.fork (leaf 44535523156041) (.fork (leaf 62127843434573) (leaf 44535523155985))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 62127843385361))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 836910939368709852820780105746)) (.fork (leaf 4325715) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 65426781003799)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 48934106603593) (leaf 66526426882133)))))) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 851768033450251791294591041608) (leaf 4342105)) (.fork (leaf 51133398278171) (.fork (leaf 51133398212635) (leaf 67626206978075)))) (.fork (.fork (leaf 52232909840411) (leaf 51133398294605)) (.fork (leaf 861672762837928402911926779932) (.fork (leaf 861672762837928402911926845468) (leaf 4227421)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325725) (leaf 52232641437727)) (.fork (leaf 866625127531766708720460546078) (leaf 4211039))) (.fork (.fork (leaf 4366867) (leaf 124801482793059)) (.fork (leaf 124801751228515) (.fork (leaf 876496006111077417330701516834) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (leaf 57731139264581))) (.fork (.fork (leaf 55531981545509) (leaf 881482221023039860632889884708)) (.fork (leaf 4391269) (.fork (leaf 61029942616163) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 65427854876743) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 4391271) (leaf 66528037642343)) (.fork (leaf 62129454243881) (.fork (leaf 66527500755017) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 70926621089897) (leaf 61030076801099)) (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 62129722662957))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 62129856929871)) (.fork (leaf 62129856929839) (leaf 62129856897103))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438094895) (.fork (leaf 906244044492244896076461097006) (leaf 70927023743087))))) (.fork (.fork (.fork (leaf 4211055) (leaf 70926084202601)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4292977) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 65428660183091)) (.fork (leaf 66528306159669) (leaf 66528306044981))) (.fork (.fork (leaf 66528305913909) (leaf 66528440377399)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 65428660084791))))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 926053502972486242928262037558)) (.fork (leaf 4325751) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 4227449) (leaf 4301323)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 137997233119347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137996964552795) (leaf 4268551))) (.fork (.fork (leaf 4235779) (leaf 70927023808625)) (.fork (leaf 70926621089889) (.fork (leaf 950815326183454880137596371008) (leaf 4227457))))) (.fork (.fork (.fork (leaf 4292993) (leaf 4358529)) (.fork (leaf 4391297) (leaf 74225961426947))) (.fork (.fork (leaf 89619258433539) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4563499))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (leaf 110512261177481))) (.fork (.fork (leaf 970605442699177659059233914888) (leaf 114912455172233)) (.fork (leaf 128106594902153) (.fork (leaf 4456841) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))) (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4505999) (leaf 4571535))))) (.fork (.fork (.fork (leaf 79724190703633) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 4506001) (.fork (leaf 1000319630567095617528907464724) (leaf 4424085))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 4571541) (leaf 1005271995260933923337441165334))) (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 4407703)) (.fork (leaf 4473239) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4571547))) (.fork (.fork (leaf 88521223397525) (leaf 105014032031887)) (.fork (leaf 122608365592731) (.fork (leaf 106113677910161) (leaf 123705863954577)))))) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123708011454621) (leaf 123708011454609))) (.fork (.fork (leaf 141302345244833) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890912811712427400822308902))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101717107876007) (leaf 4407719)) (.fork (leaf 4456871) (leaf 4473255))) (.fork (.fork (leaf 4506023) (leaf 4571559)) (.fork (leaf 101716168335497) (.fork (leaf 128105521160359) (leaf 1049843277800734667185862017064))))) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4506027) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (leaf 96218744414351))) (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 105015105871919) (.fork (leaf 96218475782191) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4407727) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751766697)))))) (.fork (.fork (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4571573)) (.fork (leaf 101717107728439) (.fork (leaf 135802505322663) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 106115691389111) (.fork (leaf 4407735) (leaf 4473271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571575) (leaf 106115288719541)) (.fork (leaf 136901614297269) (leaf 106115288719529))) (.fork (.fork (leaf 136902151184567) (leaf 136901614297257)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136901614280873))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 141303955857593)) (.fork (leaf 105015911276699) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 106115691405495) (leaf 106115691405487)))))) (.fork (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 141304358510783) (leaf 106115691421857))))) (.fork (.fork (.fork (leaf 141300197744829) (leaf 106115691389089)) (.fork (leaf 106115557171361) (.fork (leaf 106115288670369) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 117111747289221))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 119311307448517) (.fork (leaf 4473285) (leaf 4587973)))))) (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630))) (.fork (.fork (leaf 114912858284231) (leaf 4407751)) (.fork (leaf 4473287) (.fork (leaf 4587975) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128107668906181)) (.fork (leaf 119310502109321) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 123709622460617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835801289) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4587979) (leaf 121509793849541)))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))))) (.fork (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 122609439662223)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 123710025113807) (leaf 140203773386959)))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 4587983)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 123709085573325)) (.fork (leaf 114912858316945) (leaf 123709085573321))) (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 1153833264669805403740172337234)) (.fork (leaf 4407763) (leaf 121510330785941))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)) (.fork (leaf 123709890961621) (.fork (leaf 136905641107669) (leaf 4440533)))))) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (leaf 123709622509781))) (.fork (.fork (leaf 119311441764553) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 136904298930377)) (.fork (leaf 122610379350171) (.fork (leaf 122610245001371) (leaf 138003407790235)))) (.fork (.fork (leaf 123709890978005) (leaf 123709890977997)) (.fork (leaf 123709890928845) (.fork (leaf 123709890863261) (leaf 123710025195735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025195727) (leaf 140202833862875)) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 140202699612367) (.fork (leaf 140202699579599) (leaf 141304358772959))))) (.fork (.fork (.fork (leaf 123710025212065) (leaf 123710025179297)) (.fork (leaf 123709890961569) (.fork (leaf 123709622460577) (leaf 1188499817268446144018875940960)))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))))) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 127008962797667) (leaf 129208120270947))))) (.fork (.fork (.fork (leaf 133606166782051) (leaf 129207851311203)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4588003) (.fork (leaf 130307766132963) (leaf 134705812644067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 136904835915977)) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 1208304440598833874761887842408)))))) (.fork (.fork (.fork (.fork (leaf 1208304440598833875861399470184) (leaf 1208302022488926717672722595944)) (.fork (leaf 1208304440598833875863278518376) (leaf 4424169))) (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4588009) (.fork (leaf 138004481728715) (leaf 129207851638955))))) (.fork (.fork (.fork (leaf 130307900154029) (leaf 130307497500845)) (.fork (leaf 140203773485263) (.fork (leaf 140203773485231) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 4530727) (.fork (leaf 135806129692899) (leaf 138005152948451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134706483716307) (leaf 134706483716275)) (.fork (leaf 138005018599603) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268))))) (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)) (.fork (leaf 4473333) (.fork (leaf 4588021) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538359) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323383)) (.fork (leaf 140204310192311) (leaf 141304358969591))) (.fork (.fork (leaf 136905775554793) (leaf 136905641238745)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (leaf 140204578791643))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204310388927)) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))) (.fork (.fork (leaf 4432411) (leaf 4489727)) (.fork (leaf 4522495) (.fork (leaf 4588031) (leaf 141304358969569)))))) (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358772929)) (.fork (leaf 141303956119745) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (leaf 1400875) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1679437))) (.fork (.fork (leaf 1695823) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525))))) (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841)))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 137998441078801) (leaf 99517546799151))) (.fork (.fork (leaf 100617461096501) (leaf 9663807499)) (.fork (leaf 11275427880) (.fork (leaf 11678081070) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 13422911560) (.fork (leaf 13825564750) (leaf 14228217940)))) (.fork (.fork (leaf 14362435670) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 138548129792016)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 16912449555)) (.fork (leaf 16912638076) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14228414548) (leaf 16643981347))) (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 100066832859176) (leaf 13087604776)))))) (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (.fork (leaf 109963242962996) (leaf 113261777895476)))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14362894422) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (leaf 136352864600136)) (.fork (leaf 138551887888456) (.fork (leaf 138552156323916) (leaf 116562057658446)))))) (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 136353267253326)) (.fork (leaf 138552290541646) (leaf 136353669906516))) (.fork (.fork (leaf 138552693194836) (leaf 136353804124246)) (.fork (leaf 138552827412566) (.fork (leaf 138555109113976) (leaf 2236427))))) (.fork (.fork (.fork (leaf 2236555) (leaf 2301963)) (.fork (leaf 2302091) (.fork (leaf 2433035) (leaf 2433163)))) (.fork (.fork (leaf 2482187) (leaf 3022859)) (.fork (leaf 3088395) (.fork (leaf 3481611) (leaf 3481739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678347) (leaf 3793035)) (.fork (leaf 3940491) (leaf 4137099))) (.fork (.fork (leaf 4186251) (leaf 19932512272)) (.fork (leaf 32280543248) (.fork (leaf 2236435) (leaf 2301971))))) (.fork (.fork (.fork (leaf 2433043) (leaf 2482195)) (.fork (leaf 2695187) (leaf 3022867))) (.fork (.fork (leaf 3088403) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2301987) (leaf 2302115)))))) (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (leaf 2695203))) (.fork (.fork (leaf 3022883) (leaf 3088419)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3580067))))) (.fork (.fork (.fork (leaf 3596451) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3743779) (leaf 3940515)))) (.fork (.fork (leaf 4186275) (leaf 18322096168)) (.fork (leaf 18858967080) (.fork (leaf 24764547112) (leaf 25301418024))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18859016238) (leaf 28522692654)) (.fork (leaf 32280789038) (leaf 33891401774))) (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 28522741812) (.fork (leaf 30670225460) (leaf 32280838196))))) (.fork (.fork (.fork (leaf 18322210870) (leaf 18859081782)) (.fork (leaf 19932823606) (.fork (leaf 22885613622) (leaf 24764661814)))) (.fork (.fork (leaf 28522758198) (leaf 28925411382)) (.fork (leaf 29328064566) (.fork (leaf 30133370934) (leaf 30670241846)))))) (.fork (.fork (.fork (.fork (leaf 31072895030) (leaf 32280854582)) (.fork (leaf 33891467318) (leaf 34294120502))) (.fork (.fork (leaf 2236483) (leaf 2302019)) (.fork (leaf 2302147) (.fork (leaf 2433091) (leaf 2433219))))) (.fork (.fork (.fork (leaf 2482243) (leaf 2695235)) (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3481667)))) (.fork (.fork (leaf 3481795) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3793091))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 18322358344)) (.fork (leaf 18859229256) (leaf 19932971080))) (.fork (.fork (leaf 20335624264) (leaf 24764809288)) (.fork (leaf 28522905672) (.fork (leaf 28925558856) (leaf 30133518408))))) (.fork (.fork (.fork (leaf 32281002056) (leaf 33891614792)) (.fork (leaf 34294267976) (leaf 18322407502))) (.fork (.fork (leaf 18859278414) (leaf 20738326606)) (.fork (leaf 20872544334) (.fork (leaf 25301729358) (leaf 28522954830)))))) (.fork (.fork (.fork (.fork (leaf 29328261198) (leaf 30133567566)) (.fork (leaf 30670438478) (leaf 32281051214))) (.fork (.fork (leaf 33891663950) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 25301778516) (leaf 28523003988))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 18322473046)) (.fork (leaf 19933085782) (.fork (leaf 18322751608) (leaf 18859622520)))) (.fork (.fork (leaf 19933364344) (leaf 22080847992)) (.fork (leaf 24765202552) (.fork (leaf 28523298936) (leaf 29328605304))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133911672) (leaf 30670782584)) (.fork (leaf 31073435768) (leaf 32281395320))) (.fork (.fork (leaf 17517478012) (leaf 18322784380)) (.fork (leaf 18859655292) (.fork (leaf 19933397116) (leaf 20201832572))))) (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 20872921212) (.fork (leaf 22080880764) (leaf 22349316220)))) (.fork (.fork (leaf 22483533948) (leaf 22886187132)) (.fork (leaf 23020404860) (.fork (leaf 24765235324) (leaf 25302106236)))))) (.fork (.fork (.fork (.fork (leaf 26107412604) (leaf 26912718972)) (.fork (leaf 28523331708) (leaf 28925984892))) (.fork (.fork (leaf 29328638076) (leaf 29462855804)) (.fork (leaf 30133944444) (.fork (leaf 30670815356) (leaf 30939250812))))) (.fork (.fork (.fork (leaf 31073468540) (leaf 31610339452)) (.fork (leaf 32281428092) (.fork (leaf 33892040828) (leaf 34294694012)))) (.fork (.fork (leaf 46574649350) (leaf 7586487)) (.fork (leaf 7881631) (.fork (leaf 46843117578) (leaf 67116753595)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46977351692) (leaf 69667201725)) (.fork (leaf 8799247) (leaf 9094195))) (.fork (.fork (leaf 47380054034) (leaf 77050077891)) (.fork (leaf 9700477) (.fork (leaf 47648522262) (leaf 82016740039))))) (.fork (.fork (.fork (leaf 10306759) (leaf 10601707)) (.fork (leaf 10896655) (.fork (leaf 48185458718) (leaf 91815830223)))) (.fork (.fork (leaf 11502937) (leaf 48453926946)) (.fork (leaf 96782492371) (.fork (leaf 48588161060) (leaf 99332940501)))))) (.fork (.fork (.fork (.fork (leaf 12420553) (leaf 12715501)) (.fork (leaf 48990863402) (leaf 106715816667))) (.fork (.fork (leaf 13321783) (leaf 13616731)) (.fork (leaf 13911679) (.fork (leaf 14206627) (leaf 14501575))))) (.fork (.fork (.fork (leaf 14796523) (leaf 15091471)) (.fork (leaf 50064736314) (.fork (leaf 126179762923) (leaf 15697753)))) (.fork (.fork (leaf 50333204542) (leaf 131146425071)) (.fork (leaf 16304035) (.fork (leaf 50601672770) (leaf 136113087219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16910317) (leaf 50870140998)) (.fork (leaf 141079749367) (leaf 17516599))) (.fork (.fork (leaf 17811547) (leaf 18106495)) (.fork (leaf 18401443) (.fork (leaf 18696391) (leaf 18991339))))) (.fork (.fork (.fork (leaf 19286287) (leaf 19581235)) (.fork (leaf 52078248024) (.fork (leaf 162959909641) (leaf 52212482138)))) (.fork (.fork (leaf 165510357771) (leaf 20498851)) (.fork (leaf 20793799) (.fork (leaf 21088747) (leaf 21383695)))))) (.fork (.fork (.fork (.fork (leaf 21678643) (leaf 21973591)) (.fork (leaf 22268539) (leaf 53286355050))) (.fork (.fork (leaf 184974304027) (leaf 53420589164)) (.fork (leaf 187524752157) (.fork (leaf 23186155) (leaf 23481103))))) (.fork (.fork (.fork (leaf 23776051) (leaf 24070999)) (.fork (leaf 24365947) (.fork (leaf 24660895) (leaf 24955843)))) (.fork (.fork (leaf 54494462076) (leaf 206988698413)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348547,304679413863248780078780420,26611551472501694385986224773140490,186104251986542214890497141950568992779,186104251986539797038821883895200616461,22717804197570936019325552790081554,38944762041267400733681391961640981,38944762048520955777485351886524440,180786690887057399296261342489443831834,19180040270022906191279623248289334568771031069,180786690887057399296261375476134842399,32886730854116157514563312765433374896712696565796,4496476306026850073976747790373,25151990491887668129870123727786023,206045106109574001498440149221755359272,2177945403340812686520137377560824216293417,22717804196366732980586534314741805,22068687851214777970012097658523697,281815159094122286975633414628268478517,40891873363221060489675871935041591,297767842768886325413528389975837511738,204715716399240931661029344854877540412,13738239170499473369203402596375472641592135741,43567269502090665129625028923592767,31235564463070449511865100141695040,186104251986542214742670987781759832130,4753999269073820604872522731588,22717804196366732980586532435136582,180786691055417244786286724495748370504,281811994949073091083036218040371122249,34400878286054996355003299541553228,145237708880,3644650234838908657026756776019,3644650234838908665822849798231,319035490701483669729178003869753413720,24989711405599679413259709092335706,147387617371,149533528157,272040336582231908244263006,146312695905,281811264772426257750606996552715341923,233349987411620152705028196,3644632100508856551023087980645,2341300877964058310528334680027441021751398,3288099320137791868688260272231,3288099321908733349556975439976,2991094064391856910206391095402,3268289863133344097525284802667,2206991148294064896001969964121238533673771585601999573100,196739374274607258476056057037340282990,297767842709465202789834277438361702514,3624840776063483376198047174771,265862476112593791828578403254463369333,196739374185455023761037313553412001911,265862232723678548598829126245079847035,24015571433298488652639064568369277,196735561181581219780415100482062913662,34401264525765547754731697400451201,26936109646286007343011323707789443,186104252075671479867369263687937560711,43162096766047774152942870219264136,186104251986539797038821883895201075337,285804709201814690946484862032551547018,220668398865760987745790957904384790668,43242750948432238402841872903016590,180786690857339584946068513693184037007,29858083935000943687662457752916114,4199373111202938668743448072340,1505441481507866366797620023455,297767842154862020708585894520412967073,38944762048520955705410162441326755,50624482917374825577117024631034283305277406995734014407348389,1644360053834124907879560590187592115753126,265862395022569459364472591800288678055,4575694797429831507103958143146,38944752137747086612768778280243374,148459851951,2439313498318592165896321114333511833096369,754354809512866131716417206616317990087034840102604979,38944752137747086360565000124240052,2504627776457083889428273678758212391047353,180786691213871151963536491380830638266,334986145461866095073265998020944335037,4991682551232965217129942749374,36348603640774365979220955191316672,34887794776707811614253449079099586,244597423605431251003163465779297947844,41657524977320113908159717963498964063937754140872,2795589178279578608735842149644263346977369473755260227785,42594189297145527381072347183255755,34401314102605517420796239815282894,32778869862935596765154592614650063,4575714140242945341170752360656,38944762012252738377101318684676305,244587769029903480873579303445681705172,1644360048722908113336188652890461175058645,29856974723800339286011030179057878,334986145461851585601670849906387718359,44542568424457712653901311507501273,32941129103497330688016873319960796,37321971173552990790660860997406941,2693952182760441666778899550432,3268289863133308068728265838817,364893531433318695317189810527848501476,38944762048520955687408959950426342,305741587804222453912633502745214980328,92083524506270442819471640321910407802948239102187,4476666848432088471460024291564,3704068939758483449699226030317,29856974723799453788243500499112174,244591987771101040273507575079801098479,24502874109260193320881697697501427,24502874146735860711267074377715956,754359194017756354329787078464950736952285780021285112,297767842768886324675532517439380132093,3723869935167475475813290905854,244597423595537402833757533893366812927,1481023850745307100354381416260042962178304,1101580559825538042718301262144090851154053824177017091,24015571422417713554258430401974534,26936099741556029352577140663914762,383589126567563110167468049178103155350804091555877517796727061426822194663694,265862475865002157194043504385235357968,754350425007888804793213646610518458368510330698928404,180786690887057403723516010550748516629,362235075679462368285721379428263399703,134470283181828374355261384539073572209962262991128,4199373112531194322840518398235,2115496342393121,297997406499,455856722218,484851290411,583647596848,612642165041,631971877170,700698562869,720029454646,779092463929,798422176058,6621326672269627,43486615319706200879726026239840578,364228917673139742095077090018683916615,366887373664709573840884704139244605768,45434994447018386152554990564086092,50986810552303882573,37870727538269163854,49653582334344368463,138791063888,138791850322,138791981395,138792112468,138792636757,138793161046,41944676733798531495709248820711767,41944914447302065171209562179834200,42269195287456958222492404841288026,145238495579,145237447004,145240330589,145236660574,145236922719,145237971296,145238757729,145238888802,359576619450179031825574582286727123299,359576619687892536539913765307702710628,362235075441748863571382196407287812453,44218049870799285927118155486925158,1255007116998648201488961896,23313237554093560169,43744138338774028650,45077366556733542763,140937826668,140938350957,140938875246,140939399535,42593713841115384949275560861864304,142011306353,142012092786,142013206899,42918232394773811676058716882440564,42918707850803954107855503203832181,143085310326,143086883191,143085048184,143086752121,143086948730,143087407483,144158790012,144159576446,147385979263,147384930688,147385389441,147386438018,147384996227,147386044804,147385913733,147387486598,147384340871,147384406408,147385454985,147387093386,148458672523,148457951628,148458738061,148459786638,148459983247,148457886096,367551987424888527062997424648409190801,44867086978116139380684467528077714,44867007691916920606535985130705299,149534314900,150606156181,150607008150,150606614935,150606221720,150605369753,150605566362,150606680475,372868899408028190554612652889530569116,372868899645741695268951835910506156445,174747574417108054380958,27313001374957048223,36537499319772713376,42269848960903835281478738002481569,167493437809288859307717168816780906914,41945350216704183943947613135671715,43567942984996317577863393238552996,167492788613715547790515867301322297765,43487744333112172858460556668047782,43487764142570948211683791339721127,167498630502384936122017563281205629352,43812342201985809133755960339599785,24646544938501083562,25979773156997534123,29294747940331786668,33871042882779812269,35204271101276262830,34401264526974030852492955592593839,32941129142182956915685006910558640,26286993318058866233089087030530481,37159692081219635016118158491750834,2537312830125606942006479476830556836663731,2931508511770125558515583160756,2931578632419250345192301826485,26936753365434291260024493385879990,3723878398533908756916214698423,4952064843050818288247934423480,3723869935610413541557664485817,3466384448821147227396076671418,3644650234838872628229737812411,2674044787859293618926168248764,216680227991626147812073671582868935101,4753961791930654664802058637758,4753999269073784576075503767999,4516285764802221305012859179456,4516285765982939033117443494337,4516285765982939033116906623426,3941811461496542637806823084483,3941850147122770305940413682116,3307908780684068547398021353925,3307908778618033211142551572934,3307908780684086572792720855495,2753282622960706511864854680008,216680227991626147811965585191812043209,4991683760158784831759117455818,4991683760158820860556136419787,4952064842608042356492755145164,2931567749578026538715247284685,2931509719957967308410813944270,3248480404358026903089242706383,3248480404358026903088705835472,3446574990340905884939637887441,3347527697054273456135469601234,4991683760158820886948710453715,4991683760158820886944415486420,4991683760158820886948711502293,5051104882929962842485103202774,4516285765982812925730270482903,4516285765982939033117445460440,4575694797429831507103957062105,4575714142308998702820923478490,4516266421989107470946063880667,215350837716757361801984392577199215068,3288099321908733349558586053085,3288099321908679299764377227742,4555885338949590164649665761759,4555904681762703998716461060576,4555904683533645479585176228321,215350837716757361802056450171237143010,4753999269073820613670764810723,4753999269073820613670763237860,4575714142308998702820921643493,4575714142308998702819847901670,4575714142308980677426222141927,4753999269073820613668615754216,4199315081582879438439014732265,4199373110022220940639400628714,4199373111202938668743985861099,3803107770711970567276613079532,280485769175771770241790212776003834349,280485769175762097949789580204547707374,3446574990340905884941785371119,4833217762395335503453114077680,4833217762395335503445597884913,4833217762395335499047551373810,4833208089955706870690890387955,3406956073380423191238185062900,3090043418600422826864725463541,3644650234838908665829293298166,3307908780684086572791647113719,4555904683533591429792578015736,4555904683533645479586786841081,4555904683533645479586788676090,2931567749577900431328611144187,2931567749578026538715785073148,2931567749578026538715784155645,2931567748397308810611199840766,3248480404358026903089244672511]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7277275829865189150429642256748039218835811509039863103801688286645237567772351812620887757507186461161875277240310815098054571783762990546918003239304191902321549055078417305938141421000145086939084658742698056292167009222889222016749908707034956775416994929491848566069926832226258294478016897423936596083820010804561785553581822200232935410719401939026489560803025453363590182809952929970622168100472706190797213481716319848233578477017635753553973504168430590515408859409828077642599161788298273181635243387030242272383481372601050871887422488620272858025798458720943881862244897165013666601833288522758694755541080278548743134134596760919637605924878576246654766946229138498168802732452182588631389632271817171516679485251679798374680775695030417424580075994424144966220200450583214027659497953410660082566068426815489206534985906009729496515068094574114830693138348752103810909159366424261197273447346121866316350792028049235591291806575390788087058052695066113003739592109135088747647060743540082927357445115507832873392828130485133359942349980476619390706446886574164893812719513055069384547121731095193181799619405480190871762774364081731006491909870873656150308444681475614691743245344684773735308061305405694486823612761908520375385156357330562898618609146305807854757864646068269758227763298112050540487808703356770863912413443792460670985468196149202788059847523655836982968487167866319520494625335702687704287762648903823790756395996905027519025608394379986909266984634392892179623670061338073105876609323434321860178280960154960705010181702492484234502478740512823415618491166654603489048529702688567712947475961617614872291007482171431993679244298203688015894084452657625985287926278045813440208259351054238189870043156159749485765411269021593530486883555480616348204883905821071791987927989132482847529957959835640052711575807466200298023908414094156783323174790105877579266113673038129373738068131117467755009932654913266706524005953373294404870083984879775197881969626418543009142540920248619238776709187797044469894394282792126669671911905249102799768790124347725899892813051225649929855485956526874222587178780330237143141657597631724014404151736600573545211218367033775828724474479555463102152850668832947880767038395774460493497512519187385778464605787308992762603791892935433082085123082550287586099574202915794517345681149702749091972880148189953402129472399673734141781052590201053339419821023328832809217687201464317173611618645655618453012038709614400062890485681346940944669828837909730440054935125436915995392612794023342529049502487843676676329577198794069836487813288990338957798429322584155453296112116183589696542560932183007203093094917797957002982623878721229139236693993209970979240458107846830620286494508490401910103974121855342441227446723710870644681831343285331838340450192854362329562860255635662631151198024844088838764800458056167171329071273264459954474365413494173426904275287198071975870659187445394972994359935933654101310149360528666092522962500698378077347748597175171791147356246479530945504049756276619967456839185654280197978264812680512214026494567784739569989298167787511220019031508554240500596049796178811092511093631604567692538878379974935352492049459793986075972229877850800330790652184538093179197062268763879349660439561468306549017030487326115786077104115721697510344229700163182069031996228343118320287001662353157278848207285906099376859232137442341229889947057349701247512354069797012188302701215517777974555606865407076148109019213675984769266601823360810542048435271131621846726874987492230705747484053716007415469822877808741214873374198521366961163978081094759499495733702430087408730070749164452775783657498189386897024400988250440089049227049167926134097039842748912956261183971824470378223287816846530099305204574985511672622341166989941268604888052979155667295706849771707215738687536467190587323526786591818723242855521202034419338018945666367779737158597130618142710212195371487690902792534315643127631622464046378692620566535970160774070827495400665583822343924144397561058278256965491409840365624251220405975125724966369969148387855568494378689288032256844099297975713786367341407819289584322171891069483876852312897111456307583670134052089779877845318972796573099072472682612296590294928274002057260743583349867345097727882441670666189902670206121527809474900527755665481175619122106366)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3248461060364195340917863092736,3248480403177309174984658391553,4496476307207441694694159094275,34400878289681773813847194585010693,3644649025913053013600563106310,297767842709465202789816258641805709831,24015492156778941549673108507726344,24015571433298488742719854550979081,26936159182022499016046890506031626,24015571433298488598595869039923723,4753998063689829875798022033932,297767761025217561029958162625402507790,305740695368295163999969028906449015311,29856964829951874714095794441851408,4555904684271605314527447880209,4199373111055364716153771659794,37321971167507623768632019378082323,38944762048520955777487549300511253,40891863459700451058748290502496791,244597423605431251003163463579737821720,40891863459698679883016460899717657,754350425007888804793213765458806858863089866888385050,16414829489969283978913743081716961672618578459,26611551472501989533895802172477982,29856964820279139505146324918506017,285803330275256584802972368094839116325,108163253709872121097190598311940256327146248868394,5796875657428084449431003784232917345688172809172927061581793805472305,297762730888598233683335595109912678962,2945651667104091047748243394139368204407348,7239232804119049745371730425634590856876680098575943128531986326590013,4575714142308998702804813320766,2983763293578430131782427473162205243773504,91714892801540740355956259979051239932860737851972,37321812696675042520708286523019848,50624703596732710265112618263796155238288601334319262392521291,37321812696675042628810070742700623,92083524506270442819471646366687133871879317492304,3479275619725248328983523385117586881175982674,244591987919657472651178308204752179795,38944762012251852933385782236811860,297767842154855974898752072271423083099,38944762012252443301271329315492444,163707095806914341065460975316924850280859111428704,10986125392613375762481839445478491177377764888587490824801,297767842154862020560867822343540445794,163707363415856723432928767806787417432286672884325,10986215187276069888211093783539111449641133006342155833958,24443005257149693628720961217275278914985235050,2439314167962716769324110851749150204105323,2989207810069971162606565849394205813510764,38944762048520955687397962955100781,297767842768886324675622604828579992177,60669169590530669802191331000965033523227761976567518860972661,10986125390056506204159271931894597133396866912175551681145,3644650234838800511252675728000,41378651200962255605644567039120001,41378641290188386404914592797889154,40891873363221060489695665292317315,92084728773755022908915212091900692158203463340678,92084862550995648721897836726678556756870822761095,92084773446030799646838260720298616123962456674953,38944762048524497642419495325667979,40891873370475058129219219137237646,41378651200962698327502338215842449,26936109645077081523396694264648338,26611383109028836191610010159288980,40891873370475058129241213127889558,38944762048524497642430492320993944,8141604095638547892120304075643675190909192072249525736094,3054542023950636290681429926095602449257120,3644650234838314113696827478690,305078271860710985750857675836208583332,204715715834672574343773432228915319462,6179674602087384158944233869328730708110505396768729862823,2918337352985941592883281858904180409832106,96427611856398621942648690879728451308285640972216541248885421,5796875657426907450951078237463331395958005075094115221797456727773872,4516285765982921018718397141683,60668581112232381681842144953609831217031139583101666813416117,3288099320875715681430851162806,43486476661956663344217073532375735,32453885830526723783090145503744697,34401432944849288871359028661457596,34238985495089327422093531833012925,37159860451945310204367207345001151,3010985880984756167358117976344336118190785,10986215180696546966474573533091207212052285381694469870275,3005541365629554977841714969202030754534085,40891863459698680045196625290433224,372204042546194121397460360335843201738,32453905642403350847595833979310795,5715923407190488430372894409256805206649338959198568927769614664078031,297767842768886325265972458382814089937,29856974723799896564089489206973139,34401264547527393225536329593557716,180786690887019922300633359198328099544,297767842768886325413546408773467247323,297767842768886325413384274785345737436,196210475538831934647383962920441103879534943507170,269408099156990343750078204944663368059641247310123750,7405832655303098032860191661111268814701209764465127920359,4575714142308980684023291908841,41378651200962255605622576806564586,353595011675925481313622101479824364267,4991683760158820886940388954861,2931567749430452586125570872047,168821191800840131848027118312841203506587338117874,40891873370475058111207019651011316,24015403003335005581424214560477942,268524501917174453772020434195156177655,3049099504547007381474554782149330145972984,297767761579826788330708515442476978938,29856826164950110498593756398719739,41378641290187205579067108586394367,38944762048520955777469957113123584,38944762048520955777467757552997121,16414829489969283978913743081716961676645405443,16414992826172372786782687032019830715854656263,110287305129099290934127119003075736296968745430633042004546320,60631087475792979613394432014390490018309462532182753946868778767849755410,24015571422418008684149211246236435,3724022260706406842602706703124,297767842154862020560975913133717590805,4516285765835455165716335203095,134470283546630348015702813886870229444198434116379,1677031148742631301095789977472634523882269,297767842154860811782766282090261517087,19983776343620637429534239497645663160825713443,108163253709872121097190618865302575331717933470502,2931530272730134617810258924329,2439314167963271380970591424918931225187114,297767842768954025997386666142662136622,180786690877146625427060645501893612335,40891873363221060201438896029602608,265862475864986437616253205729169937202,297767842709465202494686367860962366260,22068687851214777970012093631697717,3248480403915305045320213467959,26449272401930183902095358774317880,38944762012252443247225932884710201,3248480404358008888690196353851,319035490404372015524014714357975716668,6179674604279636614940588084365065518103939430009209230143,44866938387828230500183356050051904,85178064500997042872472319033092063620190626613237173457097539,2814859607507293618933214021940750292456261,446096283949101959950209864,26611551472501694385977413647635274,4575714142308998702785752437579,8438462950027488275032746026439501,1030085803425866628615685378896,11683460271360928952060639893885779,24015403025094932410672598896251733,1101589333251067489066889520813367703064002036593365847,754360656991438892249641469608227899271229415108776792,2337505251030925999026462626651,4575734691981878789866722366301,50623894319344840063404282119353595254617918167043626877457246,26449272401930184010181749831209823,7258713083013303670230472422430194903333420135508447859554,8067487570721884187992114746770492497436524306983639159657,180791640716103037802978328794078909291,34238985495088146722386423364817772,269408099157023010857464874322448136472502234062623602,362234832558000212017263669949102101364,3644641772358171363418626855798,29857420391886331842123347839521656,285803329829580036330057194135986017146,297762730957922875883280852911151649660,29856826164950110480566163481203582,121319087369427989526499044688662689905019254313856,36348603708474949693357746294887297,186104251986539796595883853344057594755,7405832655303098032862185503273322958962461807224272720772,110286520491382366929933045035138450415955378744888759055946631,200727545634048443732645679314963469193,40891873363221060201438898713957258,51227329934146511072095737753639636445397044492077889541215116,157129178440825475785569305188822543174088672088974,206045106109543777319787973784808133520,186112365584253710502917707556035236755,34401264537855839094671104567022485,180786690857339584946068513695331816342,5877887139399834095167569058277640282284994991622369881217373697217436,19914371984280752450276400072592597764486571597561891083544396689228626163215282312096,22068687852419423748623281525494690,24014917728420868575359661779751843,304671740017555762533667748,186112365584253715520954559344517845926,877110178063228910823677028420314276625794020487827367102616015791,186112365584253710650491660146248520624,297767842154853557047076814216054707122,1041742300027648121659454734575142978405582151581569973,506871652666041377594949934154736686617693551745575564811230778295,24016086405474498940258565040116665,3723869935610413561348873786299,5068976845076986322774993786293846632558644252972099560697561722393537,1524632498866206437547954952149249011487683,353584464694173729691511836379152716741,26936109645077081469344695127151558,24015571422416532836517127920325577,353584464743682867896637870471059149770,34401432944848993723440653826003915,34401432907372293315395946845311949,122050195010910968587551288772991579211297433359310,27098388727737259745465289083917264,24014917718748576448615305640973265,196739779833647096794409754901029819347,22068856289649154070303106226590679,206045106139284562441307294615890334681,186104251956814728986137381747525161946,30505942512518736502702754286441436,186112365584253710650473645747202167775,37321961263987309521768161523143649,5715923407190782669520029395435310441926870443792576325955750838801387,92083256788441026918718136559600734171680938529774,289786957275600183955413381805773591536,24015403004542750683297541253534706,12489789430711962809576680876328945417437352951,186112365584253710650491638155479389178,24014927634359919941346655232824316,36348613544294975356118543554843645,354245183993957794326849152608494523391]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10444711145886093487366154719220398454459030963545452788963766450489689300262042975915101592310901144221952880818077991834750275286047849313636624265672162666919876300691589544978121565827595158596659356215990718857794294887723433139953180434903089231145858151298054755539230745399117467603150724568689630615600526973039760228999899824542812346544905327846371863328864233946870962796373856110196161365103934114273772359108053234193221036565853831102849411318036643051853121051689760866226744763819752857583833164196999214331174568333665885249823990141909802886783926710452146996710008580614113514724895341827110789515408609541783857969906925144194436387942546558091982177298051294882253159989484406941850441286157015253008536222434720434167002346477429804100332319034886214336310856639254147429221334707001924375772666373552236192281102948587204430485059183262883393355215356557597307520253785692922429563216057118742890832030771373204326665685186369677381731091686298347002060070684275695299779869802271776605011441425179800823360332658664202134155928912967952839054633665523045415519034361271847278839770870749255267956268051420418488404568049263395356655386546903144975358717889096540365557825513015128265665405736130800553218502779905009452683751240700729223294398824244800363193727775536563272299355033475993837326780348835969422870310197523704537659706277756152081888352751859571684211257018225983927109804933121374221878285635852082520209914878994253747222971994661661441894565508729278892661864018047251112245257157825364541633043406382624010430034461852232219030489967464962796208952405047352923567931663753270647638500159722325343477076072116640926129608251405642061033242626817301805680330216040059669827292934174974393007930869757235649880903143671484960909188139080649442929026634846264397960850560288004696401514799334464191369542138520907727713610536300851900182851420164094374058238819129094128951336807124893676578391272192661687747070600409642626620875431347284808526332668621119851046721119242934613231168020482108596629006939688884365677089202463857364534960976037539082605101594928853356359838606669208842602090887652644352985557062294776026832879960396611542939552927634684500998648652820086717351598468423250165603897899846578008569081115420770462860454675343366137149512316596716956575122216834821283107334598130738313119621269625570941465022755218358037946957834257471135907854844084120991790608183591280257198627615003969849759462339096954200183734272766130527164019120496003653083118453870994257595336009990813624849514246103152476384467814424169670282523143730642086200118335732842953562879434422659832639494348804815769348902696333070179450044765661563823472724039428749909569933246438525772195228327344963396227297783670431078741793343474255788890861948379818592177001549371764506439232385297589125408594193174946777397756163218937532480549834189403548094839862014448473544113888275392169935362876283857425154665311044324991957984182076325484749401486343862587765118585226008216700211861197273330965121009250464771425183732809716555508281729082186570752492443115699574083005942335209655851633779760592951869265173832488441677665171682316934989548575756175349305765764660177393595451828215658250313174876067618683476907439478899030160326513914937522204902740908340535045113882240232098849215700611873851142505149468243823792996483023280016728625944794301322890524157165072698405524898190140656054927277500519199822929185221731461513887107414719762066538773226255905575070404427684352051256682039795496978496628061591990941874397778873223661782054800472882840256179875721702405902527814526041332332636027096635167278884037153329716284174965729720960328625154558824137874650219253531857228804066247314553578057666385537509530704085005160960221164353630403610639839603827542846839849266)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [180789044280397931634582743388680098817,1524632498866206396442411031896805045703684,24014897915335315691232747059418120,36348603708474949819476128852612105,22717804256813466701143979221193739,29856826167367962083766625080087571,289786957275600183955413245449687634970,2983763293578430131783608064782922655077404,3307908780684068547398826660894,281815159004973679185611375051235824673,3186981884937509261166841196188580395832009051483356757530860223400359035078612009,353583896776796470836774495817057768491,289791500574969112473224703885473125421,6253336173601333798580968969486533119197025778808425124910,34401432944848993723449451261203503,206045106079863439670147300489048036400,87584989746502358205011343222704276196696526397458633279673395,4199393661761154389335370634293,304679709011008799199695938,24015403004542750683273349849846851,24014917728420573355390289171453001,24015403000915973224453653729416266,196739779833645886687998519554443842636,2373971972710146969382724467216177908061261,186112365584253710503440175699204248654,2931567749135250637747737105487,180789044280474099126541025832138445904,1524632498866206437548103048514997416825939,35537218124944732582975341588059222,1341079759840592533127041922650637665795547761786491993,29857420400348812579478538015904858,163139021762849325776207669286774414071562491236059224707006762077936803602106470100997219,22068687851210498055109441380160613,38944762012252443247195142530569319,59463573672597853981112356173369148333886686391015804340802664,40891873363218994166107038874834025,38944762012252443193167342312887402,35536693226277636685843594380776556,396258745804447006292667968722012533611632607879777255232276740675461762520176,297767842154864438560044946779058639986,92083792115220801366359102228858259138560774771829,4152292578640210965257829860595602936772432779198090346847355839714422,180786690877146625427060645504041391225,41378651200961074599653096927499386,196739780002075849433127916062397174908,180786691213873569667601768049503638653,40891873363218994328232227413595262,4991683760158820860555331114112,34400957517844730800042557158233217,40891804034950016888066559675470981,29856974723800044570442618959860873,2177923469780758495919401224712934495098000,265862475835275876673440246468148991126,4753998060147964961446329062554,25151990551133297450350774944732315,4753998063689829862592607720606,41378651200962255371417799433360543,40891863459698680045163639941600416,1125550649918735085047963709301205781567939051468231842,4753999269073820598275452966052,351586728002387962581041538487933834406,204715716399240931513455381269547979944,30505942510100884917547477791118515,13248014767462003996386473166297070361550886079,1617136797513722098611619777871552360584398,206045106139284562441289262626000114896,135574623441,1524632498866206394024559392667546696291541,22068687892318255800852101250421974,2967431736566874059434691923898569961903320,265862476172035466043487901105787507939,5062059176377816292,4536115777825355249546074100965,37159692092101738334143883918808298,309730570083692253662900326761542587627,1426203646406363384273394832620,21905774902143333542426947486848238,32291319492581300620417374741435631,22554891247294107817265478655644912,36835133924361464071286379633546482,36835133924360283479665662222243059,36672854840491326993900825301062900,2931588309728765365812755436791,3288105366537777359709937374456,3644649025912980896623501022458,3644650234838854561045811729659,36348613544293942338454814940206332,36348613544293647046421249882330366,24016086405474351366305971874010368,2931508511770089520916028691713,3644632100508784434046025897218,5159836853209985630387390551299,186112365584253710650491660145711650052,186112365584253710650437616950720075013,186112365584253710503440175699203462406,4991682551232965217132359685384,29856974723800044120025480812860681,297767842768886324675478474243851687178,4991682551232749009157282829579,32453915507237153225034192329905420,5308427139790646515001352918285,5308429557937433653837638604046,297767842154855974751142090884727706895,5120204632899912386988392813840,4753998063689829893392087127313,4991682551232749028954397742354,5051103673118555368540612793620,4753998063689829904389082453269,22068687852418981315028874801878294,297767761579826788921004325803598550295,297767842768886324380366606660026766616,92085041136650255401567562208035560173265143862553,34401264537855839076652308011029786,2693952182761000181303219721499,29856964829951874786153388479780124,34401432944849288853340232105465118,3723869935315211555790528484639,1617136797513395243755622209810845401191712,36348603679460730148709630933472545,1524632498866206408533440133488571419202851,20446610168748161147707222080230692,20445896999212123640973902074778917,19983776343617473274591194992452153023139321126,92084862730672714473234492934260305258058386117927,180786690887050145741343654714395563304,35374988619123491063346348387079467,180786690877146625427060645501893743916,38944752137747086576750978258146605,16414829489969284127477428128339126327112668463,754354810092729078972239756392219911877909099294102832,163707095806951563424863613256323665909032114623793,1341079759840499971006083886958106937775303147144090930,1341079759528382104999911124495221279551628607582901556,993848156205877428237179536917616913653569662451258677,134471354156624449348985499728125682831998405088566,1341090720299871455868478204582732670669390417730377015,13462195190891048582613142280467436236435774788967937742136,32886730854124797821054468377034102546341315056953,32886730854128785505061630166314469766647735489850,904032306555553959089378864881746533872071292051985724,14898705445667842835254130821634550266201412929,904032306555553959086863776766251526758219632680899906,7405832655301804404521746210157450099587636540951109178695,5796875657426907450951078237463331395957985266844560836098429167080776,593311274314,6647326245212230987,513830664386489704215614796,5350289552529528141,6791441433288086862,40288301559726196495695,27422946905149825990960751887619408,26773830569670458164952863059580242,44866938387828230500183354170774867,3644641772358171295239509677396,1372169386949346168217570119713749303432533,4199335635830786269336103490902,3644649025912494499067652773207,92084728746519140058179238802206854930865313420632,91714892801540740355956259979051239862490114397529,6179773386811445075262088781458794800256097912710598890842,120214932720689239837918688706040357950324769658203,697744556541807669723253712067481104357032117459976003161161110876,110355506171332270396682402819027104447519955096925,1269252069309309763796052773776183699364047160143353182,814201472454037045340901836424670958691408456309642591,107068426675780922542468668416746737300568774969810347809150304,75533641056373511594161298666802743558808833403755159675213153,107872386159347065404812297706829627713147262336835170689193314,2430953611362396539340380868236401094297677196968004233141626540062892783187367268,24015571433298341060680873818592614,297767842471780716280275107762575250791,26936159162678652884555691091957097,29856905399157844589200000361731436,903432626623872046108259688990442475493388348928611255430068180333,26611551490636024402067829469484400,354244615769562942805932459465755432306,194750936535881156862761511874672274102826211317110,36997581365657911747542756737947000,23059569502703561583224357057891538744301950330,304680153228277177519576443,304680743416115494377624956,244591987919657472651088220817162933629,304674839449082445487805822,304680743343917162851341695,39593719909542588390183142310385025,2896563935017990779398043879188531699062146,2613538739583402997709335349766056466322819,304682514447683748802991492,304682514663882919195841925,304682514663746579753997702,304682514663869725056308615,304682514447547409361147272,304682514447670554663458185,304681628967930617632527756,304681924043765008807892365,304684285551278810940708238,304681924043641863505581455,304683990151172052455134608,304667607748874417678488977,304684285695328028318897555,304684285803414419375789460,304678972456486086734386581,304683104599356929200231830,17841968310929617843360738850124920045288560023,2177974647330245900247975314054124210230683,303084430005717963307719608188052837788,3005541365629554954867992271770982812095901,2177974647817043542611947248771773325907358,167501876311915843854933376769248859551,12132977521493746355425041868187851863735145888,92084773527703884619529689950133077192996951594401,307072114052502294407260610101258884517,2482867651986213782816719768465545846199718,2613538739826821623515131243633750286144935,2177945402042579981707936028535229224818089,38944762048520955777494148786427306,319035490701483668695998192959147775404,29856974733472188510672266453357997,34401264526974473574346326309705135,180786691213895330036846605238414874033,36347989610424589054654002088646066,4516285767311230720409042425267,103855629320431061419871504087568761932467701519322201112810932,4516285765540217175348414256566,1481023850745019858370272204675566182569399,38133128897534620452309307853837759,1341088528850579874683707060563653755558327435864217024,36348603640773332763379050689336770,38944762048520955777467745472910787,38944752108731538506212998047077828,1486422505706690099261426591667148027958725,268524501917168408700146433696177460678,40891873370475058345429388405020103,6669938462343560678408810398684781040038360956917002638793,7258416750035660455936413127104131861711655966292182144461,1486468365370321746775119955514709009077712,44718510569351846925782,137185236439,26611551472500808888218682208196057,366309541181893057318065628,754340924310495050934469026095783428536055699197662691,2945653665084260771625838496511064713041381,108675438579187818717323767465488035768119790342804965926245863,167500578049527070769899166919892047336,20447006362761438534693826219873769,20447006377269433813784914374825450,20447006377269433921871305431717355,167500983806663910856501515074179339756,20447006383314800871693001177830893,167501876242591193095536730384099579374,167500578049519816181963811017108919791,1372181352435643098929260732647992895870448,167501795112952788819752311604031919601,20447006377269286239832324698412530,114991852791363937016701158514015606261,2613538739583165305968680361026623908484598,129613766680392173766259738898721936888,196739779833645886687998519554444137977,181453658516003892809472141470023652859,38944762012252443229207136328717820,39025852028118293500097601745065470,92810431741923040662872553801247843542103087844882141023704575]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 14444285286920352687224819504726473008771600019066229258517288749477700448560576993703425609441148180377214938785982159559305627939264473311659827733503744574131200364798767715102893761943545720830895264803219870346810854487845272343661751027156631990039906959784764423472832053093200306855045005187131330587989773173686799505790608131640842606373215027452725485119742522403790528477030405708720459185668731667307641749323210648433634132292799527802752960569138434518759976367682109143268938670874303389147891063274107049212711677928552221710913519921853441151646997208760930244624229225124932068738144466219478946764303037373234375044850598119413123137438481941251191598774356744555265055400955784881964813571810341747137193605461529494946792134742817068988000337575067020303903114272304025014079448480396997472335188364937027227611329679425227378610879336879948060000930763529521213688724692708638750512851327476172768536106712264073603194113199695454676496801685453035538724225121801496201483659405933511601289150711107824418787475837554155326828289873093634535212230667554349821146536278122057449132277992991582906048810509060292763852309608845475877129952957365347512538148750377246300247283832879841417529971340918771516267748912347738699385533446589751335356556695337916242936990715476325052606457290146117245635362053049517801293465482495793360531087885508686197349526970965287498442920080191426221340778942179885350387416090364257936614674397482493375015846359437201800715424037167795807040038443131875679384545442562901939651711227092519144382127104409753896789186070254057143665395326075742249156223305883935432909575807535925179438585772864441858175595541005992304758596011975787036874931428382695379013333606313939803646798748449184879056658781498681423740917801388843191310466805034292412298289541778924341784074716578427608420200966588142356955410268582639606373204672450596918194375130152448610561339533465251910213528262382756084508930085426735355356981817507298602823883603292211415317944018069547892547411017610095289815716729830872735683388951977285035585935649872403661973991332329402736643389328595749205594453306548327434742209561094193785836085783929862165229136962860245682351976767339434710147440875505410738025297236485116830665124425150882254404162521664270217700761053146760419091660593232178982878109236827395270895294243310214088567564501168387735025158848659505038080587950634066325830622467106013986049915667888520960580267882854866519132225069727321572193432198691535517470514038413536231511188399641966314748215340595206424102721339981790663653035819419413277842107586874451077461919291154640713881101164458885285371637934168286689604768395450208737277661419376047760081135336321112147305436382926817368331764516261204665332965100539612877020672492491142906472753322447434886544235339185213764673801298916436042629022335201184936257790858099162548056769474208937151077383741715239934832784237936445747140786977308199790655617600070305490396592515082299224611396152262920170553829917041272141034188295028953947256324822423228630857725931919854935621116556729199967146702988808649357129909311910684575735129804781020022128307564202175453341805904011874341018759704255492272556213385361049545300982035184779413319284203935957768101913878047617670093639265510416673286985830489185964599846904132324846978193220162292556499932415019111880082161076686792016558483115634223375578858103129010339747276496487314938784300802437698437791500371634354250665069922213783742799704298736698329177158532063488973225777533270274962858037981585157954003937450214242206833992303478406667049904900773437686980575501015033406637692610438038459944026635719530988850436434972311529069038189399290928679742791248648990963829331981703139857671603971251353075947528974217081018950692299202626710609061097352088889685249784801732812678012283625288010409718048376724909959978470788746095832958096957650101442014136472791027292916364504467828652433881612081778830411396513726390383372366642199294297981882403221652376434767781105598525657089701807531409703942793289565334327654190870958268167966861127291001467417069113520189626020750717126740232117420738)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [6179752428145430637704015772586672594768104383496088458758,1372155425592685787500090389076367903331848,269415041646639487052476478322663701749358368716330506,1372133491707964475929103428456575379183115,1350355423794887020073715765645985611781645,2009142084206316353665429595409670446618137,92082320037348006271012716755748982316428905977374,20121814263321703611332048770864675,7563025313865621661329880052997294695966009062885736436877576062244389,250579923974067204580091319451956549160,1524632503896521321447080547958580232590889,2613538739583165307177458696760655954187818,167500983747235533644998143027856184890,16815703892950562350283254057313397214787245628,7258713083013303724675651048650708224424578444205553358398,13437687242166873782185520519217122676919174591394862863936,304680891188065929563772482,1372114217902114755345994541365300887295555,127330048765328667597485678810617982544341772659423031954562271844603029485527537257190998,200602340616972689394713981067160445453431839528536,112692808209751889221397693756816183067255675589284896092198490,414701902207551367940373954499741959019755438367488696541899757148,134469391152020434022850906368064383060078037079645,304686056654878271123756638,11240844286324765553937163839582417212773275234,20446332821815833616573721490265700,754352616100586246172508275563965397725168127697262186,55635830523656556090988,20446332821815833616573721490265710,1372119534814177153396031391069793742788210,20446332821815833616573721490265716,24989711411647997950219589423765111,896851211069991439485530300231509665159085468995076461676002678393,15420195429242695423185893659248127376473478652859720898437715690144857207362400338030090550384251,25151990495518135063633940775212668,26611719862572986467047950613255807,517868495212399523656745412426483123384064241291073196,620648939685447999867782411636840121944353894405625364572911053885628713072494366868705837101629261133428929791039163,38332839206322810706287417788747065173227211747266620296241512903364078515832548128948457268175474301025443223252,69727028315974736964402841624533827437189010753836506797154549424036599643896821899468490192433223415,538831179954708530139809917545528358475501158440998659,598696845941259650302349632251968293274484908084008708,90195651070209430727008054692895285640420426670093188137359110,51428270752452520159904902083527627787438785240708430890964772,571203816031259457860699561070607083650407753056781784787597674485204710639249762543614075300240638973757,38332839206322810672912620352482845136709623285533901282320903061921753265513695572906047946540264882874587060141,15420195429242149017909943101747281688808768810007609504737423744968122779259313728338829089576881,14767376950851242060328829962459059,28162522461257026085841003438511892154226978700883478278191297370781521848,20717321583033830096860599672713295445207350225580516171892502925002184226753330730880462809951437495323181334761191028643714811142215623,4904503608036449232788984820684675591489446605925023586248,168821191800840131848027118312841203530778204542922,2220638281557997985431903059542921246203305069700253534247478173235263462604984473686328317906,1419779519150222843108739495223837127534107704964655111174741056538645279612642242546811653748948458959481391761577044922572344498171,15420981817640606746016120508659752473813838534438604875235271164634131443716508061106176286988287]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 386948369149055226964457670927701320212412692362596538302120472494136758332887937359427998404918683428847477562463292060067675505936074153078148864508988455683903598903437603978841681121999873641209456455438073640758911422216634217915635860804562245568517367166293722419039184513038494428191995136842759661741661437972363259355694647784812264202321632166096094482719464934958508303316095142205382689221186072627296005768938940771980845732693939462632712741796546364767992048837671677879471497213984772814912474743930010460345023274108038541389708100135553874308804354231212668500616140207718116720926767617226975032002175268684958568751665222046689955595286881785399383455456938225121794631893802289114576708683289433818124383701547090052162660812725253854268851591050764850645689944718970244081220709240758704906487156890288822815008509085980072490125796831230229195353433058644032068745481048506082649388149058640251505934681721550322402987971880716628135372741371559960672539446180783716859016677794867276772492032864005284161837711598596341500486181599573863036781494978785382131122527168831237177473346827825594771766381876050978239448339356116635650467476258840507858504664253583639879640121409431694439558238213351391702100309077787274938994366697558762125960150199184385447274965214344650712004507600410289949546066466431884046877774224387412484503252359446824364908914395014157082983712102769907288655395405713772539027424844035888849929560984444430872934079011180492638483768308743529218007607553979071498227042285001456300240233603476016188722120500247030043101711903162272496432787820149772723412667430279240027353240002644868127969843977462172759388959332098213042139552022056494495584625429334827409011101642132701727963370169083647166056683318507989815065428179148136063752539761928791966570361887698106344108170161510783788313776479810258068648938798617972800026339745240957768474685843010595755298260579005065884091523817737667328545083959462171487328026944977162777444322250590140741001838342591027918453357977694425539544308661459829860018740675212915904825607118499607162887465525387959863558571563238219922622358703592462357600109929568716084552571061070699210026260006439186961940327788539415927831167543019633850250049650051373671157586552927847015873102832481538328595668211762777817470602901147774843836183442210449188623912435127927614671980074721446191751308502715947229996573464394367238933070100649286077281580569975335553018152714737296057291233342782217842099361177793712070287968846993160771669204902295260558577552262152399725787820757625022054093032226818991867349413482986533411043258037064963722248871288337354540453440298779380131562572556624252895423444452098875297499164545246177106796654946999288346405509615168863888821735731218297420704381927943642647535626817472545575506531096595377663762101692033212268073304877152434238723382830808123999620888415005844357065918268616004201728173522129805993754680149457294218258)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20121933163596276451316398278875221,69727028324120393889293482071841351829479758697111179881773398450491511558061550410555739243978791076,517868495212399523656745343101840923402786441542080689,27199261859457655008761632232123973675539013422486216219703924772664148584910179801290,1043089252608919197488635921791410748987897572234211461070583878490318617476303905307662227666,3564775287422538850274064275226008150941080929289356271843423721965069947062622513,12489789430711963136390431625088583875760265584,129132435825,2332272364677099623360876602297908755954774197952888908468517666396557,571203816031194266741092205132524354092728496281565654133970745603544433140454424450510641893982754412979,1867657666951008656531718016350904251956456936221637741642852533383579131533433287,414714960295807440694494571565200576185863690067923354357198264787,70000534793193603307674922742066685451125127806039046913356046869442819963725179425655030002430876120,1039013687350778264140787112573453394860528311502425559944040649325409054938243322058333231602,3451292827681464843924318618318636613909188149022101360548148551653887]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 25086699153307714859774284344682655232800545805189062716755244803128194804824647221200350673099198020124002559591629430347387230527582877061796440986027941462066500940338462876628837760604017056400110581404768463957205935391038034003943497343989929282673331508232351154177942825844594408196079851809755695601293501290825339200932165424200606254638287241143013013304386355730173561042047778735626171671715653977928204317175640192917021095932335268994727737802068017292859463476913551529928513748646549459047793222756717699311979385028796706800260735391767308363861883256045503404183210981232816805959688059850628198718403581545483564753188546854384838546234369922114971711399329990481499666440041067944660577749054321486153763779802314597884803434584304314103174909019152792094908704942106025368898979054341842776009528833354168093438651908762109681807667704711254813969656593111103087205738173943795032683371226671130552551892525884652815559590934878314325646131621418691635734474780531352537194764038324024208335804450063503097923244290350738752152929288830854302912461774052869797399765307379071847328217274030018280998718937561192986683817389441442204040532475295127456767271709171356521220559787232228331834317143713213595307717065062458693869877491002044707783655397074007608825932155656029045155127987265873735158760992805511735799800643726822517901900036179132054834498899386918182325299552403998469361238072713843093627839847907201904139596420321542605391593764315084702470092247732391357186776246341985590186989191212210321383332934810940910759839406424525821745762437733028759925194254345718269833365970869279172569707330417489585833858573391647224759662687868724443615259741942117192732387219732463352845621253918433746775614840118381944604175772674038396487470370357936545388748038191076591002147721160648972949516201735563127322583883818307710196622329764959133218526538067680478873426327581425218479993593945032315073395397786408862724639989849488503341231381060022839853536942174370698563648126479021513491703135026766948530943096668499251013085785141355212613202226625313975083981692004563892868636670271101265178728377737249100464445897390494222143512206451650036702795603839853137993498265272303958682868786939462774201895614580679486572251640757872153250147008557320609072504130490063680069357879964758549075648719203105495835544242652089703849458966179705842702922976787382158719722659108655768756777303235407138987158280464163469775724394284141893808858765479350942632329319638113961707520980757876169907670830674636098445366578888412078464376542788353875001921589660220341027923890005585282162450540180764670063789326615094876402722515370244602164342147263884218075759081616578591140807655418477836155853233718278764466241143878322410707430641719165842336792512948334048266265392812247010212528937177564217025828505176)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1121691652802420556894952824491749973465661,1350377358653203604282207771896474096933440,4463144892267073285137925789926160090047296138579181574723,4917943988301961796,69727028324120393889293469404872870885974533607959256003759897628804146376294697441902100561721924173,11770930726238455742492128213157137795812541453980384270931,1524632498866206397653107702887325039336021,12489789471925170720959584266287791493410462398,169494825810252061339575711529594788604,1393966071599688448204440797799331644775168,40891873363218994328232229829516140,6277856101159150978954462383845848132073218904460268837749,204621648580040768356577621184374288500163381468088,112692808209751889221392247909717452266924388691758927520471993,571203816031169821313636863460233853112961391827764597954906194594737714552057980013298805323590474505181,38944762012252443229196140943809502,2052750737195558539920108088950430420278243,2444758020976639353407751074371501905779684,164064799629235660356123613927738552562452602428391,38332839206316795299441161595139558742562337014978178969275292634167131295240646188017859911574724159123673422843,21454689053696641076874156810237892664099740668,1867704713451111655496739851636596356346863110187305713247590060722902750470740991]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3384084821641399911055150372326108909994880864254257937074042088831578726980279827067232275350048784263669790690952517229195393709065640791442527040283810405171530627940185471690532435736845495674922205245961784728293368800266369843025395677072848692688455073470721080968633446339463128441216935195437512573043407232305792634085959591419165257592816552723252278864907615866784940241036511471634431353834423870291729218710767961296752717086618129114644463784756965899619418901589990792752873214232717547332710983772752694483640825605285959410099893591015620365579141094479573532353650990470321975409499957923376973261419307627170434732564781855290036420838075933304685359625807460428795244445675927260172547534274538874348871952232813756519130184319400173354425063221201610220409568916215105295603146509719509713562405982474629588042077389046336135775228106325492839466179933755019738618940017841261631121156363271321198663686008144225179809661941474905359190345726652658577845469072277403691112279892459627062081338341276211923435672618627074249778318587178383487491528348774318831785753950873841784317691850924911103759273047036534668463792032300267517856063958923370234565452692848546353502893616654392352575324014018007434053114346516460254660016196032379848027878391559512475898924509962441068797594457093011097211319299333174423183296779345262664134668094978704941238039821140372415166645658030702776813753606781855515402166944591321239611083593308918207010246410526417050434963661926907897107010977492142775326874803044116614021468397186877490385358573552159420943453431283295213561924981919559343952037313370836988111842997358524053401330207244788303377279689511518248427882734582712028282890273826566993053563267357632574814567691096257503022894715708025865956734949471568642861058304645479407421616510507516929063931929717019306654984819865705610291405238704878695352540714333020931072732482113187355834183517737937701194925291694906049967819377399108911582038768672893064870042197702357526340495680434090348669530057136546262493649449168547410946429767582239910404911504388191340249197145355808973503609914363402355943381900837261497031112921651875729533332344264081507925276307967516003611152881244743882708477103322936652151445182691563493409363815646908684074466105741945057238767159282828922324580441904321662272993232101915439493222490388755243249373358892294537280713825175712670709172741063403170745724786067656072204816297834058594055937325813055153899308856644891084836169449668746892965449989832653938369732518785568224861638074806316456014052448800093179181751960316726388238634743340198744674916293975329071080588261230588804249844545308777355304453863132359213540973617335976447619225116706044014471509525656713752758242647963332980297527460134238873926025956660847247391268807581036116052642141521114763977033680994721156305805509368312024179578157942774348542123832)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6179656625248747121254911682024029261363737179533384719395,15543218842518289746642603003897582607146054466993367496338784542306972074859436612646,9220331349430730766974208333640776657069884128832175217732,63216369120712925077238231129382265931270539287629,1372169388653326091840809323926851637648474,1679252238127253286167790663634127684518041321947929736,11419353714359808061744604094665748332825451659,1524632503896521321454164115701681256406156,571203816031169821313636863460233080036485773162239697976178791586642092212547599450704786281960564694184,1677031148742631264828605648797723414404270,11181841826083676473380000651299780200640700987268133166266,110081533887843088527236246557818744346009581087091799239957744,1372183345060543598914105382561635200146681,34401264578959464535507890432220411,2297891170954439507351533886738,126832725662315891106222037360337801041114192576529012677105941171681835374252086667943198,69727028324119896566057084047431848861817014254506323644273872800468391869257574057813460464730283427,7780120748998461793858140440369422866277914139750720243922025647627501787173291973387275414190903239946706369,3142362125283620178142051149017062542543451210057470762687847324312111838284651972,949720677459239104253347377932628788972942631405169794226075620701788288456942811838442530999182797741544,7780120748999095951679558722251280126912358894303484439164012605791531975061846032103710543328446123049655797,11240925961405771630699354824518926087965908474,167499928735060728198413509519644827133,1372160748022237136271281257838088991809022,184171508442856376156155194215159562690902852509183]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 524536214589378532034838797649289898578111122678135060558625491071394689500961868947717507038981489588594768826484304086979556952852713966239634366286111097545158502063098622879066789907520916501420613307564765751689135816353369201290161285905518878796597050662689224487732332953240012893382533531753036170734435697155855361623558799675082559459958988074464205670129577821479153240481406640233659279727146127141931309423517569698320527011112470782639987900770255178600325464706686326613854087085657026128267588620835596093678511929433618275322214132458732932011483325429537278462950766994589205815322580019610948459996314672474916100854599545113821562162862001098389720418508339052034549583237458652246102330149135486237818730082035967582564629841382921507713034184916165003241050692417779311155695193743235922848804509860650355092156253462314342217397311939110121789469815343636898709009232207494150844745781507718180892320632208842841569098221947549849441195476146945489901173444474353576109677051616473875068358040179835596088663336848930853011416491545795625651568910912436608287261466035516400485165975855738038551708143574348533232179309113164061476508618527325479373300448474505627675426429939515658446322822741894299909700488378968877715437366874252247959931693690229622038016921410304635476908486350286465713426164468406570212009418694814014081771792319032709820765190110539233883672603415548180317873110136787473748724808402198237556726289405406601492241632783033349870164379943374916645515146068568517637059978273677517463298872034150910201777852890090560652543632074758561313495565015601686511446701945928197305831462662705086203051949426234379259728858047503704148081670930610136955101660217247177879845165714384220400149888913342586347567230905458972347949683217892295783148114813653830371180853466636636136498174453096974575604978419929923455727884983128132896046587592394677727002863738963328501991271898328265571545508549728229633108675233552550895882007217237417709718113250941398188482005307163512263216626367272023776866286393719134371400669593930650513389567852618298236495497952744998541720017472184897446056715309705228377716223297419285186517135462606056698747334308841184951046625388313193004291065475972512892187102901677379055277786846906421979352280671186453526193871275621518804914752366199297151868651895901188838717435879887912105283237663878288515909175096585012383832293059176618270443081609498569508600610957536322201178851520594284880936358549747464188659225824333080140214426378235129074058042540941275544112449794718933125417788401739101447574161572409847016594789902871516601448346481249056759494524557536564489597147398867661972214202152234745411616038390978796676404018870438787084071534955345613731638413588561594396576486984440122036710796708825384393221848076139280650994303729198966746927806144107225968545365251526223964263698897153417041825)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [11240729950786489317663265195383698181415542434,167500983747235533054558217481074679465,13756434334738458920286540386274510658540712426056661737133,3451287887150496818492932560293899229735865931357699609062779901091512,69727028324117409828324812434110483402891329731718713131857719079405965584421607739461391610797989644,3054542028575362420558354125321467535957774,134470283181828375653503998912675338342739418324751,69727028324117409828221044629087765053393030093189740689953425063514358914930491654529798272310157078,737271216802030819380141902323963903796837007551220789107124281212,571203816031255377820382276768580963404563313169112400965911236699337680424212946037197807276284830654353,222826552171771989614504732019179471627616213400409565214189437841732340157902968003239830,4061494402338743944429374548431067262224546318332189918730632760451292760549367719,122494552187985890464001315257007349378055084888718578289741906238363827634138610278900077486786650111]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 382870280894547495232547391908945112912160785450159829623501748896296641383607288023759085650985437270554731738421044485614747825031092484030439406477247573740125257263947635652440864339850403256772636233562513533580375027840812000495150171358988973892674582284233070022512747952264107337388208616108881184896473565637640776136848052278612035393043360492038423979811188925664314273607161696802465669138698894480140489025245130956203915013328359683434445608203732043786133008959183269472411454578707213197330304811393940524428565129172906801169301571436485619068112756951439686213789176325625004398447750513167977977612946295133653712952612668257618294654869109312285515890486101560703192328016259306008460815567893593207153617434186942979417819043700926467697628981191253631971183335617225878111010513157349104953144817076322108954263454713132689752216042083892404095406085004150371816119441853927478462641955574397697796291775226591683784619718084745124729266835397330067068356046430291891997014417413949336816363744146175185576064181659339276095396430213599737764248011327978563992231084801594456473612216505499463521569766025287291076363895884027549014792924190096501904364924611754965328831559590996710985657167575443632862471888184066945215766577219004894905702465079667257152557341657022059742481464545082161305395612078882645860789686585841204443586951167062523616494702297083094537546984220841920828198211838616399174890567372112642082741915325567696913125004068376067726033522650998908847968138155475169930289741946236159689342538136707614466596657546054322770449490077374288276672237822419177245102409836236925781636571803550106024412236817613680237593900110277397917141858593732502088473594129023166958197554830968577440561727897745176278013660449771398165202978868396823233461012350591566273571938796832899765712460246290620271057513230248628729352502302428927224278405988277065875862131287871712572851345603351940610383572838949736098090832003253011588410857191983073767128099527255768135822691457657390585143631039268870808475627709943413933771525118454623382121640893721079721814693421795852051978695987573390832161385886680320852031953208744808463873452446760926876719661793361997042355140049795731737805545235959285365754297736606953050372633211217986610310587358899966477199229752533116718979907296259676964792115356454927057626933783982870615148956146045004820861574742882923291035011166568600337100448384568149417747408865215903429957242510026110635371007488010300748699633941724963232537724800868014051585659681633828224763958575564225321082881267826129718838320877178858198676356668742713229604870907076803150428685801901857436266726486484380781641277933686947522230479622537280597196712560967112311988343966638217715354331394303002411736979263683689932355825474188926607458668000823185451152072686177108)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [16414829489969284058152785928357830932761715021,15543218842519283921672105968938237531462127615243133977146687809142956197713093763432,8511600137221363504421514236854820383029097237340058833275577248470443657075327151299383586300279,20446451717255293780304226616091003,754345674726148625252232894812721878862451365730886023,319035409542134692260915478464971940245,167497494845874428711314642881045111195,38944762012251705233330202360160668,34482592276900319325133417457000862,167500091311286483508987324590247682484,92084639668788845173767338208438497138793639354836,38483200977827410948917451909155325664424163787434185575234749931345501125443123621967210359001842487146320077311]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 17101885657280585160957179342992197070361016528796114237922718148499006651974040080273472970496283960005764754706516428639408450390334238803414553181569792910797660501013037995158089688619293440555071736887366535981913323170045369736768402190554238329373165108199854567151098582681114657200917810920566054306180243940891379588568350162562663431225241291963261852661845435164371574297364306968214985443705396856101683394063789359225085492171261384693819721409078773157806958652240723885654887079084855834102774300780345004917230688718684034524898498726975601126479774073164363156643681717441430836667311847187212349194402785824483235963420717226377609448951070549713521306283932401595071246894001826369139609233289305138095223096110385438555100043544235191999907341273927517261230717106779729112986275922562193895451851453722339546504739878856830188139284603895938018392062847189091715093220154153933049513134346254199050014314160015805018216883389113120645663144621299153449186986418100375358240527192564439311859532942441559177961754683607657438836457721721100471965281644490021992135510947953704489983958540348377249149239583859096360984844813195598729210953656614094491445680832682427345093784423763547262358202701301401612301940050875055914004063707148877587519231747747564160521310562877929031377234120556991138712951656272382486569732456336199685317515999818419671074817208897346857833331337088474123962788043165414807234580435157164033357316186183976888801828405667755803623411048726898442535491612564969243209132699894686608513282885977219373834502673158173678116534707544989618713380872166339397068953465779311880894420768493236329106053030088667326030440675534347012859774329799714482722233453914881953292744183796095388544580369580225920433903507053568246324892088601142003483215153165223976896575396753833315513295920498579494277334747558894002265593129249369386813678725994753484428745577531881243089497405295879621629079103205348755239880357710761178449438169381908291034824391997645244473397937169146069312589916404182639384886617182279248518276732585051535672543208318606730088647290291011209060782482564255512318081829147895915257742691275825845638480472561323506876639648963174224319312935661683058893694793663314225228608003402905702312033828638226012947996825984561303576404486958382855379578698416096115574900020042927764082060302066487607165859303732641486504236425323913518577196114231223028683967435089732688214842896479378299044294070825594841599509975202680861619453141187613930388692579851220400271942089551728477081749006158382997641037393616174664451812413384181875055607964489086157120059269075541926273404971666426853087755808218720457799844789999873060888603771496169314318375616431095809926236962340071621313110125966703421432673451224318906393567305567739102226515973784471708)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [96422560520621502932613863599828821570016227989912783956779549,11240800740818788458637373220695373847963673141,1372146788937464210956123212732578598003262,319035490671773107753040889792034120259,34400957528726243840259128787346016,92083212246844314605985460792568588728322287510213,101247494501270727834039113004698589415879398615219157074027255,304674101200973144989672184,1039013688625654724660829374606193311145839420172605914112082992982198775725950957550557045497,40891873363218994148061854039778042,297767761579826788183098505442708857597,62275715549400606483866444032154246845973866195437539482444543,618771587533811806979369358678448075233761963391172267041672962822,766339855072591435295697814654795394055215613273711500,8511600137221363504421514236949190069994266368797575767816580207948530140982725995978712393294795,20352904059796142966556806999014143785209135845547502045282068726758776396287691585038031036302150117763580526760531507354877643358053375]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4375384578819028351965144885394406023705562096846917973117762301135856533791473505324519506464782319745471242144646443790268752699288457614344461223883503775383940588596071918714087037464333210485481879960465190241335172674459864521503660336226794626772287091078877977866158298246287404790601763575555339684438768880812972260967258384591645216896220623551341781202082029100026873613814920304359183940004310341349946249157387701823479448818836072346810406321871644813914924339284764827000862637887173584464653853231197684198428610863402859661644208588509412407003433502034373570300582175160400327029569210990740113802702818650042895780964997968533529550649463080231685850129900479081650786679970505548979663000350603544206816307619441465957779716303467375868522634097574316064021248924417756955146260520930846507282686198203778231936894806640591938197666885473400606671185300901514563072739229758305321644104351293874972693649583475563765931791724150651092813151394890091472668408849311504651230303317146641463917506116815639346967574479907296995241185804621649979144613707903355843235930582214780515378865977123782068068001428522999725781505430269168310784034486528376652346873120634662427285481454544955991209563763904989710068366077280138445256049106471193521683088997594615978372841923123395336975458765168215318567025477873089363504991650724416334222123064815005770546852140293800701841076557386463368010827171562042537661601976676328256330750067932826941729496498783935621036841172427563024739502786122906548672097892670532408546051315711582624650795943136675353407368394496542351814841955583097811213310936312072299963635862527319361423910246401130232152911607502728167245680473719695990594259320104034924927556927249376088881498283204828817231790832999391535460553115914239923008262658602353289186294547981161496189763168127132263484964325868706485235043878603068478655309447843013175083742484600916491228169483213133123177843246884817527930913760731595589140678452827906891295746609143788696864713027245898310030080769740384357448316550183864996992507529377168185917315906483198323425716848312698298483257630674352451487238935204723034759295199421107404070492866152687015549707101254536285796953579129880032150034350112095063519940301548568466205393237909170644264742825580438514891643434626650944653135802710317327229080057161616077085499591848432585610224664343126103454025575540779382909763561019339458302959815570413016612395054866343487926631326723920325594098442210575544464619915904639198302096327371623695247277883117197985137838716077372978352207146738623112014431598480852836319762236741941852840024664216733080301376992598089314536242334474695443290877405132018666950006163919248957339999233242016411163649235935788231832486285598890176233136130920975698605528166954523895958003236657859849192217101481161175633277649254615452844843620067719430424124685952561481180)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [11240729937492586440175237724497829315684082698,1039013688625654724660829374616066941287731596354987650546335113338677204232791953016728167878,20446451717255293473909913005106668,122494552187985889128364563422920618056328420772533832081273442480691157790161990142016112354371151341,49475155621707171735667402992317962281732241549440884847538837245666043391]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 41510109858415691956464824586206334190479765823721624757026551088494014120561545833925488049728088790312440796338682317043138339778928887787585906031525508312943986651327113432298579665720722199887420526293081643558015230308938927628628530197742983471623329394300846733478004185179503386390493309103704873822902850838526049462073868083506970198204217636035277418484626074495025275748668747800280092384713240288904911284965168441182246630391624445054969948921563342379633982534968359122200662633262535862493974055575424483262137758408450588608419109831834047329444389444247237816816173833811285697284337856184045540457844837001711208080353953104833289396735225403027630172383401592169055740801132183585417150823590619162749277382776078698836743560654656343931812323008250517459137004852377363470746837677575426888344614409627499212274266167556125330655517729867035391624983956379221436214465424548462893284005095486879090572660386718296927990023405387440359615881690915943126912010880406730487819452708766982489431048250701248091193510410107260109850413643279360691202703147916213130705958836769131440946915411390119800403033259936608513459183583132526937965033799394919293562141813182115385185847471490728086665943594124723246613643464934244224750695572537143572333506493902975341194531509459473505423051764761309523867390186851305225381883691980514647221279196952936673259393117719519604669217202750917084536883811358804978947552000404799637720083505747980561007984316338184429850313615157014370598020067063347151207460870276413430261698925750210340953886813668583183968764892453079564327976592520154212438962532995200173766545248419450100995344315489387469344489001252914269274722983743299930571612286959127468812500802542661941088144233864491750531384774502167035531321156967579893414355935544547244378664572412581544801124486045727569652778194938930329300179042342234254638886492586719678824930967011654149589481168851830796550567814713075227603984675875835199799102794148854657106665137483195805309904255643205843861564273462668221916259032713449852710659695072147132231514040694576842742744285719412772562035667306496682317193431044980625631959281944262468339817126615123246693682413210377516380416349922986128751836500677189021500536901509021459499038439954214366655681353891451516233202996155675153076763711660811284696407613534490256207080480754639476197376042005081752379690666678241881677564926593750953471771254035563668678985073165186184002133445613185788102009347571920138022529120926088660458816912268680863028596095238149888007356756239744701466515598815326008409693334951328183270426886376017541344166238249375920173096720940692388868710157199398392324460438553940387292685409112514583319190172887055989152935924875154141780609399095220876264681191397873509366879969477675602561469486053491809319701598430093056454046765131320724966053523403156185740861493884782166930536237765720241861920686744)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [297767761342142301378211313020550784514,310731128330676405767251459,297767274564311812705121484557294511634,2439314167962716772950740700583035544184355,163699558133280434691098299566108959125587755476536,2613538074969167414718341292845084120065594,126832725662311367756448898267357581926982351095288807875010130979272311453915865625503313,206045106079863440555609041424758810195,34401264525765105032823350836504154,20446659697231835538518614219433563,1388519559968089396247232813258726727657052,297767842154860811782640174700135720541,304683694895006758133311079,51227329856306566083662546465199446450718130730608559728928373,297767842768886325265828336594178811517,1889954889749159928508948847170666085088190358336041373982856757886751564135245521,5715923407191224127012849011952195775077135993583318587563041615652562,15482510456825118134332140901777048575071087780186622055054923449018080044960444425939,11195665625187754118371030811754408379378935509,297767842471780716280275101165505488598,29856974723800044570442618154559191,3248500959786183054730361087704,4753999269073694484289868015321,38944752108731095784355229017351898,20690553754882764001783997689243355,1372155428027060298278788465278287975818972,75533641056373511594161298666802743558808833403755159674726109,4842287437783944506046247850013192870421537734322057013570293495863029689092739706450030315821106929679268150207645329118,15482510456825118134332140901777048575071087780186622055054923449018080044960444425952,26611719850481367213785215750383332,38944762048520955651366955906541286,36663613475681846271812945831373013539505639246025000904132392460279195368,167499928180405556846685500115184264938,13143681514011552953858130199951982725437948920181880727278,341258444614200913996833975057638725687079334980986607,1393966071924207004280276369984359984277234,766340952403125011735602949102244562938254856526997242,297767842471780715837319056215852984078,92083792115232100210011083796616990550865181812498,285804709479109633116561196507926570771,17841968326880353792779729324970604768652699413,167499441600669652384740437931504215831,3288099321908715335158465963801,264601704430422185341669738842721093237459351382680882737011860034844299245518393471969059,546329209269126762632302446688593689638892361587204096438724306727,121319087369427323371008308165183199401885728614185,3248459852176353591022632314667,2341268976410901087159471533793017685518126,4061494423540962643308825484634069071949074092577479301791868634544997950534625075,4753999269073784576075235338036,34014232583080550222812712390285434417471441739973202957039753156702086966,38944752137747086486667986565900087,196734181383506071096749467152341542713,1955777362376276748352454699239916960476601672028752157216314712184128523607320818173568624451,269853729645560693939083352834664277828,227315350190563135494370182953205278533,12132977507537095788595041802562292032582756166,285804709439495551859429021114890135368,22068687851214777970012095779481418,6179674599529399421802280532147655670729726334352127567691,36348613544294975211968164664452942,167499604147192101635728553459038299987,546342266106686852926139896741452296699574282502429909944908457816,9220421154325051195275072441810212456965071771519739799385,2572473293030673501095086791118461500965740577104343742782817045725271071566927274820367059788915569433195055509365958576,8511600137221363504435086714726096836307227195319883341177887041612853496641953530553810316011493,297767761342142300640305512475030202342,1889954889749159928507341418691916153489169451454877764832560425405385474371069928,1955737572874852379087270183855719456777704170211139460250870689633991162242853488657787529215]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 9954490151539586827296869155752499387750996844396450272872467911174257326407448998041236802231915810402211425938396667516259564743248987800466123143926888293760699048703603757708392444611486416038249724779897635049210369637931352924260628702811671434828080944833751360336700455038355602663477135302583379185309878701282124853436638165741646325578768596359877364293418932033450097779237448681188398207024820259517114060011493665938367149986078169260412910210834560484086324821156134532754387346228801128298964672232464857962855371542112144517857702227240263811756402699173659023211362180815562055652804943269652016300857978072332532862426179962684783005524310474461122732167185994973401330964856283168299915719397650506604630199609315166467612219863706876264788328190304936735868882502463875691861962630103064659856363199148946950144036315248084190270579100529531014703889938671318093184211209544615419582430505937471295609723531731349930742838249509527501277986637054255458198971857492833171249184813453477934924433957275624420432812195919567795142357398800506437977639988757857656744325110287575262928061630453515403107045843126961180635493949958312976071222526809263809276820911105076519428208523149756849317908081390708662636342800387765383420365068146422546429988641483861234437932253889919248945177127544653111995303722585730765021066645965461194831460919690785476531653490630290795913613412684765132739926635729376522942272685287884823646449606457593134677654362006960237050315187536086478537532952168808649510350861268770711287057978496337078718915289894181860449086701403810756855031793241673468532207946753551472200471528344706460807718484520867532384248481128404740561077957393570694479055785961182905914230353311218083340725302030024421329075229186312228982879196158406649077860071264211146499163008073976661757098194848625503800679560699260124435733664074760120898767099609035556497924458283003780212549241097354968132055506752013587421981540638893035719040839916237958647428643700667422453321355261777109444980952429353846718925960177491401645095177921323953390080235851148775425001368193936184265622354204645981415581481982753191116251367193876378683702956537055502009478586805974177728871628843203129137136477872627665313373237420748620262041785300362017366340463368363162117886721033086518598652523030956215911901946892014345402537568959421159011693223307235960574745159623330251519727004785299042674299122499821199347817315570786331295763225753695747110022348856487950022134922886500717326519258492183486066914031043484097847298425392839989175313195367774443968174421568005240652142428179523261172664570168625974694446203758310549063484882853831988757964921563256166189964516505622840055451027066659852192370127823186518659815098836156367270488586915866690457413981295311404783467730347613849581637051867597750107601607438189283187225010934830978113499172687635885959880172205031289811971846527170919543146343764718460770030910073115031001017961480706929903863263102563062695200300222889358068949692798354208042388359122537263028252223301614087048897128039379584603796804910793689996809976003699463510441600453414392918408709524783234025869)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [12132977513519271004861706474011898592958654498,1889954889749159928507341418673956124306749907590644658622822544503172214863014281,12282964470233858628496035639849530852276378062945972990838932347972270833199235690220175740742029,1889954889749159928507341418673956124306749907589995482838415849661926053425293710,1039013688625654724662265207475412104749770444750351772227439886119177988719628066445504653715,126832725662321318860405041490699124645451482964273412163979113594426041702833416264853958,1108274403851622742297790903392970282471042718702652497549496236371759712114477922235839523273,27200551357255264147258273648718147069356170227152352786627009172449340288365672802765,167502930660467731416352584273773504978,126832725662311367756448898267357581926982351095288807875009982426467597208282877730597331,1372184008619549178019807972448682385910231,126832725662316796173657951423124197693434316271972937790667447752416483143852818495023577,29856826164950110480574959842732506,2003750069219148959219023051684461569026523,80354307854042874266981993063781864525101231337775779966921182,6179393204922288886552984727037808376326283809913328216552,1611744787069596539247104495065132309948905,495787893498646078977668458441674974730118558709229839605596981934173900417516,44174573954541525213627325690520376686739324574880692570006373335037291007]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1325004357758196024445220245092205937644742886525121846595065862651576223042173580611851922533755776496258860981840545151909123431609843215035796220837233071246423660768015797309070247769750595244992538634828048942256930371509286650932618537032036018448024553304444855108372685069272322652411528195970778830290461794923225785610846220448519343424858226307789804326298000441321527771910652647794730658904252142581290970712020878709193342456161754157213512191961716833681562298114145532774743134749985373451630549235125132747519042971342605975481246392277772704110970026884520789382140392111666170583810407633563423619058789671953401371788995385312952937288143942189005658530358009453807722230050399407270603934465652852347591997958335165242170725197547745280209659967810828228356986384349397941834311501046636925093098180739331262975959122557879165474235391247380300455058049809887602835383241239242690668134258086946102536294205895651756984780933447450109334964390819090857922139025353564541361267514346896486646752338835184694991975032694443728917064159017672439732720265103433902308112819408283153025926977510419300316874929119277499135883849041910951935788438334868785808846457583008390109740902100697508759693886246712339904919028721936798267804483182422547580918814977972455176202724662300439733846939288605699143184170376110434279217190263840400629178863243808127757655002857821270050944622605183447195230501062434940955084851046541822020631017110217341946826394762646353856539554670859199420525907499673524480562449687307899392661480722799727145655282634945594243538211813202647522338014986012417863505514264897878208796910819494343582271670084537709654325906246930352806337735524510906556068466437861088346092999778973962543912670645106133064789828659956498700611574956829194586997201802609838502211095908656924056533686482782729446326452603144502313667785281361888094409429355398888918296616435768176379949639352893643377052719887677854295121267307507649405087349147681566000873262067371054429282314947027631907457770936097345572053328728195767135733544103508716996960200616565776833530565657941807033945880335792109689817934970167729392934394535578068341732925172623913245387630032255040123498446324464361861634643521880632993235117166305792824697026650870949612474977926624387469582327229649192141214530898550158131991539590477292646461046784430581918625183228608683442266901197726252954261959564226432590001277724657965343929687502757123324757417655017528994335089696716398328688118453052928802505735645829076940341710010459765240572814394969493424611710468740716894986314532489498299090925494232908750192700020179064014149906669589512790371491798059276588435328375839843144232536894392891317091434972104562514896095275441910632924824849701082483395469)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [353584464723875827563219691251489122820,4152128008698785462276808687237191562702366871724564628436075768031815,230707384002582999085368825521723159781641709648361024031129928637788981406689,1039013688625654724660829468995628942350731002258986535708743237765423200968020046094702586856,126832725662311367756448898267357581888068773830469574618498633617688553136368714093013996,24461643318532229146637773258186060155017324222837195698439408921236985067264556682450897528481617766774876141642779281435647]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 45919869370207155050863026937564566038336794412890314295936731249380113477093315357458554880195608167320262775821273817441347946830075660450967444141765379061782731919269644844855704216933637321954978695970869393158555734605170492185794925150346873632669511001330592651449805153093857368557898513474022529958447785075750985193619933578073372144794120756509583581301417968416606956216435333547600702200804427042814647691543121402009077052428747891755769596025865349816101217665430092319160680085887509851018548700993642341541804006960520722300360832321573316563217941322956546890735483811482790112210531701391740923527817735623876111700802611145489002041597139013795153284860021112939939437363677862925902785293965777965160049468427064288540015318781844222114539841852309619403816995537966439573235674565868131920003797838722072779379036168155081074986725169153985043911193125948275364277095006940033760000003789977271356260786508644464683407397797265935753038999250450523947791882021302471181325472307487383923360450181447320183106029963002114935124914885151357098351414980665492459548018007782044231203586814867431618043483767963450978911987592113943167208166801080384747757415755729382534781015728546623889626394857182753279179379009641600755427877850916922901428587339305134569774168584194094383880586958469708630628464369059648536244750024578953953622216730221948876581134901569990931062402632110586841634790760685534985646680108549267935191529099141721305986198742306887977160786420918643263209690392670657136902305818838470321007414726330584446342516937905512167749475816095456425381602646946050152443618793342758596368996287231691075384903866186075842507434425735276099382034232933955649203550629921526029083652741032785038935086331629381031158593572524278576396446562923016022292529644161483476316373224627865523375667024910677916553983033372421835719830096290879696643503300998176761430001101285088308881238640504707696184511571903506916935300294681632291172463536816618773978859440174226496360991046287679505601025291563721976886636681434798507384835143862704452460651449385316364251717630423414596715269617525618531500027615098306421525768012696466568465302556492632869445771367772323560006291463011654601804623302407842286016740772949841817671777520406917653161530636851591458147742086937169181331845113124364893016902385630299214197936947196879075528027092938524199019588729879730492759852090914655517830918237340622118196354769133368779223739158330673976464107350147624946836349904371533261672641677114874280319097012785334774902743380391785135947689495620994248649963483168835370480375759695304229107817571862823206572899640284381690688303987301362043169538861682303814305518217611736156282132940845399194952462493656796919119251653393769800981180077735121394236630529174358972129587379322936691254736452908883642588)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [230707384002582999085368825526473173945549960411406956859665440374197837737174,230707384002582999085368825521723159705413807078856870464411535379158364433626,1043089252608919197488304597470889409516630944748365124033458171772923480796644038420272884961,40891863459698679865019657262738761,70000534793193604279061261806184180435774789325421306451627639910741349076130391624690706018079976787,4697656369363697670416062049195370924405055071212231252179462785965766588839505308436758841648557186112138642,230707384002582999085368825521723159705416465616077130841524660862482481524139,15482510456827547724341822117883632411384002393612407309886388495736832580504558611889,1039013688625817766258610647046731969762730414345685365693585730630240911027398501070220144111,5053047557539255820754116306032476394144609163052401946617571383159003326523211395838948940266342527312485076211061061062415106203583311952236955286861089189375]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 406840137054556663618622259409000303213044871581519733951625309525910990268315178729596923710297511441923438184078638020911188006559889448181861987390730497798985989682167322700744562884312479076562692345771574446843355755642425450822015700432886555943028040403601225904343633011709674341813805122802978213848594697178327107769203693516393430146056081807857571422234993931733171619671771489779220958741140164800547737483877385545701579863531772681590204618660087328890941768582522874537293437727701601782574389604117694186699803828538120362513262364270109112811432403678915254713605253518776551817186057859557491693376751953852371835534974007124179560606606050289120310772289119894777632485654237779861412392914454790649554359278713632865705304529462369529577678557691489781284161827688418934334326857505368126753859495179833353307961791813786074423140861981085648838899250401744538818671559745316031696354999837028457019678276852030688634079590771426096214539417003806986557004742987804808953017649913146611499419023201582708879159571163856282868849655023166509215678850140049049616942552548437126545359702387591660661014955280734817672019799144343442629335253049112937558761689519459815742868431928108375071938649707760209407759856302172542740477696208079105708801626358557226928005350870929961436815630029699859878007613776840286244828467208690265187778833911621008025977767266816145850956156174033984984726406176329786464326129252797957103860350211103511235931944006863042089750596017441383470741586186579447775043876489352867661519663708634279957376829495707537222367029694130359288164589228091741146885728403611771856011718228320894279898174157066164827218780241404292746846661536885115845135196439546986617462460476802938426953949881122288738244334579510780213528868492501992410753444696264906676936371759553294862789305509641818353595427784267438439844600375856830106023047703321395179508092913827376383075390838575182320537672310410287895700596178022740123278437475968193278259361386177723743221214614629260641332441725017897780223188385420801413979827218246359473505143330699887982445075569842111994707492735037764523167913407704196856026498564336131198331370341497601403229096544952162572103211107624868264244973733656075928118068608159973997279498848938543910825492381333063578656019052611314128169039093057828903200030866664033369438387732737881394377036956984476513004509132669045884542706557268481235912851477161660150316292773315916543830071666663410589231844620752537337202322120639304153767777444416609583004143230723472529074694132732701248918573937458174103911865693818183696105239732047807938983398119890290316758958882139278639866691038479735093470452614069544635232956254023330131404648061039851861016330828313163619878522457524)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [28162522461252807505538186709194721643727271371930770320056449691403005856]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 417 s15 11776 (Replay.Compact.unpack 417 11776 176570197857469139441279274785537494460346996973191088329728267412197514591643534835665496243720710103253397663938679241569768152771966400558483460313122221852602174744799040519320507308933160721209856901054289396158856983449969874158097734422633389490061149711077337486027687245071346440390173503068827866006494278155305829844125154333119862498143662649549639333931518987629113266913545111717975271847261771517952533563149173839921269874581037828651683109123571311787238280371696713599734534552549083648904051457000668280031024031835828567113175859320694980387299343984215116275387351250440061141168092702043521933747641390297559575317106344401725741191524973452768851071468460974885412915743657084061263068118074995491025212308807169347603469797597537737369347015600371251768298197338610460068015603471736426808073588341610013434045105146428122923002943975304749626577505662065511511105206399437221166387435238513814624800364812502592021918970105937038782794452226656567303794370428584402824959423777337215937093362889739210883833845356703976308900197435295555413860863460397810823216654437980374350241619980334640562124367575668741840934489959075984499887473932058244832170718731294353445759455728544951639340287676467995411544325350990469510297329685568735120602008997478504738844725380599606856284841686312401627718405631207720542144810285973584031195662518548770501256139530956441612568542959374295411047847715514775626413499432794474461893268276550770837687747277222629146002914713791085512636678173945546009276658724173891064435167846739062318453727447728422810093126156090430922279925477443686836781809066049912640518585032102357379090189884240666423014920991125121440336812778986590464923284600521602534690432441586893164720042148055915037727031913115752075441286040448621824842805968717770850664083020181146096870720591394305575981463245906078338865212498693515610586712200588524318245099467199576601051197891532474597149342510420456484149496650678667105602193262737719771064061073518565586059055837059914889507952313654540264712533256683671470084355569200137527323129065220410597893779699193675855209482346640415440513597388355383305532844189235242967935534585541031603683717547853)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 68751553254255957716805885739024751620195230250808997921173561820871863042056 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 12192
  rw [show get s16 12192 = 68751553254255957716805885739024751620195230250808997921173561820871863042056 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 68751553254255957716805885739024751620195230250808997921173561820871863042056)
    (b1 : f 1 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b96 : f 96 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b126 : f 126 = false)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 68751553254255957716805885739024751620195230250808997921173561820871863042056 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (68751553254255957716805885739024751620195230250808997921173561820871863042056 : Nat).testBit z.val → z.val=3 ∨ z.val=27 ∨ z.val=45 ∨ z.val=64 ∨ z.val=99 ∨ z.val=113 ∨ z.val=123 ∨ z.val=124 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=193 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=252 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b13,b22,b32,b49,b56,b61,b62,b65,b76,b77,b86,b96,b112,b113,b125,b126,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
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
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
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
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b96 : total t p u 96 = true := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j7.mpr trivial)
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
  have b126 : total t p u 126 = false := by
    have eq : total t p u 126 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b13 b22 b32 b49 b56 b61 b62 b65 b76 b77 b86 b96 b112 b113 b125 b126 b127

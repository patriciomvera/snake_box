import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 4374789)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 18143619719177) (leaf 57729259741193)) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 4210959)))) (.fork (.fork (.fork (leaf 4260111) (leaf 4342031)) (.fork (leaf 4374799) (leaf 18143082831881))) (.fork (.fork (leaf 79716807745551) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933971894293) (leaf 4325653)) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023)))) (.fork (.fork (.fork (leaf 4325655) (leaf 4342039)) (.fork (leaf 4374807) (leaf 693292364427837485998026162184))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (leaf 85214231748619)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4374811))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4325661)) (.fork (leaf 34636696870927) (.fork (leaf 18144022437905) (leaf 35736342749209)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 18143888220177) (leaf 53328528777241))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 70925010083873))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 727958917284696619459446849542))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882))) (.fork (.fork (leaf 4309291) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4227373) (leaf 4309293)) (.fork (leaf 4358445) (leaf 34637770743847)))) (.fork (.fork (.fork (leaf 25841409253391) (leaf 34637770743823)) (.fork (leaf 96211495673899) (leaf 34637770711055))) (.fork (.fork (leaf 96210421866511) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (leaf 63225610018867)))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4358451)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 100609005248535)) (.fork (leaf 31339772813353) (leaf 35737953558569))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 31339638497305)))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023577) (leaf 34638576050203))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 35738221977645)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 35738356244535))) (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4325695)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4292929)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 46734412128261) (leaf 44535388905541)) (.fork (leaf 47834058006599) (.fork (leaf 43435608825863) (leaf 56630687899719)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 47834057990151)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (.fork (leaf 4260167) (leaf 57729259987013)) (.fork (leaf 57730333810761) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 4276553))) (.fork (.fork (leaf 4342089) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (leaf 4342091))) (.fork (.fork (leaf 4391243) (leaf 59928820162635)) (.fork (leaf 51132458688581) (leaf 59928551710789)))) (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 4227405) (leaf 4292941)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 54] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 54] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391245) (leaf 52232104534087)) (.fork (leaf 52232104501263) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)))) (.fork (.fork (.fork (leaf 4260175) (leaf 44535523156041)) (.fork (leaf 53331750412365) (leaf 44535523155985))) (.fork (.fork (leaf 53331750412361) (leaf 44535523123217)) (.fork (leaf 53331750412305) (.fork (leaf 53331750395977) (leaf 44535388905489)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750395921) (leaf 53331750363153)) (.fork (leaf 831958574674898568059919368264) (leaf 4292945))) (.fork (.fork (leaf 4309329) (leaf 4342097)) (.fork (leaf 4391249) (leaf 50033618231379)))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)) (.fork (leaf 836910939368709852820780105746) (leaf 4243795))) (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4391251) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557165278745624596)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 52232641470535) (leaf 52232641372183))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)) (.fork (leaf 48934106603593) (leaf 48934106603545)))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 53332287332425))) (.fork (.fork (leaf 53332287332377) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 53332287234073) (leaf 66526963769369)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 50033349713947) (leaf 67626072694811))) (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (leaf 51133398294605)))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725718605901)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 861672762837928402911926779932)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889394269) (leaf 4227421)) (.fork (leaf 53332690034775) (leaf 53332690034767))) (.fork (.fork (leaf 53332690001999) (leaf 53332690001951)) (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150)))) (.fork (.fork (.fork (leaf 4260191) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4227425)) (.fork (leaf 4292961) (.fork (leaf 4366867) (leaf 4391265)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124801751228515) (leaf 876496006111077417330701516834)) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (leaf 4358501) (leaf 57731273482279)) (.fork (leaf 56631493189671) (leaf 66527500754985))) (.fork (.fork (leaf 57731273269289) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 891386950410734484999266664520)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309353) (leaf 4358505)) (.fork (leaf 67627146567755) (leaf 59930564993069))) (.fork (.fork (leaf 68726792233005) (leaf 4334095)) (.fork (leaf 64329148555347) (.fork (leaf 64329148555315) (leaf 65428660183123))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727329415221) (leaf 68727329300565))) (.fork (.fork (leaf 68727329169461) (leaf 70926621122665)) (.fork (leaf 70926621024345) (.fork (leaf 4301323) (leaf 68727732068443)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (leaf 68727732002875))) (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (leaf 137996964552763)))) (.fork (.fork (.fork (leaf 70926889607285) (leaf 70926889607277)) (.fork (leaf 940910596906454227163330347068) (leaf 4268551))) (.fork (.fork (leaf 4292989) (leaf 4235779)) (.fork (leaf 70926889590849) (.fork (leaf 70926889394241) (leaf 70926620958785)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 950815326183454877938036244544) (leaf 950815326183454880137596502080)) (.fork (leaf 950815326183454880137596502112) (leaf 4227457))) (.fork (.fork (leaf 4292993) (leaf 4358529)) (.fork (leaf 4391297) (leaf 74225961426947)))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 81922811273347)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (leaf 78624276406403))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 965653078595662189055595044870) (leaf 110510650499207)))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 970605443289509498214958530568)) (.fork (leaf 4424073) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))) (.fork (.fork (.fork (leaf 4456847) (leaf 4571535)) (.fork (leaf 88520417992841) (leaf 88520417943569))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (leaf 4424081))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)) (.fork (leaf 4440469) (leaf 4473237))) (.fork (.fork (leaf 4571541) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (.fork (leaf 121506840682651) (leaf 121506572230805)) (.fork (leaf 105014166282395) (leaf 122606352326811)))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 1030033818471898054197563752480)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 141302345244833)) (.fork (leaf 4424097) (leaf 4571553))) (.fork (.fork (leaf 124805644050563) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 99517413499013)))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 100617059360903)) (.fork (leaf 105015642808487) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4506027) (leaf 4555179)) (.fork (leaf 103915460059181) (.fork (leaf 130303739125805) (leaf 97318390243373)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 131403384971407) (leaf 131404458745903))) (.fork (.fork (leaf 131403384741935) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064685864255900868649226977326) (leaf 106114751783085)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (leaf 100617462112307)))) (.fork (.fork (.fork (leaf 102816619585587) (leaf 101717107974323)) (.fork (leaf 134702591025331) (leaf 134702322327605))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4571573) (leaf 135802505322675)))) (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 106115691389111) (leaf 136905775063223)) (.fork (leaf 106115288719541) (.fork (leaf 136901614297269) (leaf 136902151184567)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 138001528610971)) (.fork (leaf 138001260044443) (leaf 106115557187757))) (.fork (.fork (leaf 103916399665325) (leaf 139100906021037)) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 106115691405495))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 141300197744801) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020))) (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 4424133) (leaf 4473285)))) (.fork (.fork (.fork (leaf 4538821) (leaf 4587973)) (.fork (leaf 113812943986823) (leaf 118210990497927))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 4456903)) (.fork (leaf 4538823) (.fork (leaf 128107668906181) (leaf 119310502109321)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4587977) (leaf 120410416455883)))) (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003))) (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (.fork (leaf 4538827) (leaf 4587979)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 131405666967751) (leaf 122609439695047)))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 131406606491851)) (.fork (leaf 122609439694991) (leaf 131405532717199))) (.fork (.fork (leaf 131406606491847) (leaf 131405532684431)) (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 4489679)) (.fork (leaf 114912858317001) (leaf 123709085573325))) (.fork (.fork (leaf 132505178595533) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132506252353743))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (leaf 114912724066449))) (.fork (.fork (leaf 132506252353741) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 120410953392339)) (.fork (leaf 133605092925651) (leaf 134705007206597))) (.fork (.fork (leaf 121510330671189) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)))) (.fork (.fork (.fork (leaf 136905641107669) (leaf 136905775325399)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 123709890978005) (leaf 123709890977997)) (.fork (leaf 121510733455565) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)) (.fork (leaf 1178586625400023222798062420060) (leaf 141304224555229))) (.fork (.fork (leaf 4424157) (leaf 123710025195735)) (.fork (leaf 123710025195727) (leaf 123710025162959)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4456927) (leaf 123710025212121))) (.fork (.fork (leaf 123709890961569) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4456929))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (.fork (leaf 4588001) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 128108474425541)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)) (.fork (leaf 135805726941411) (leaf 131407143526567))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 141303956250857)) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 132507057873069) (.fork (leaf 130307900154029) (leaf 132507057823917)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127393965) (leaf 132507192090831))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 132507191861423)))) (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4456943)) (.fork (leaf 132507192107241) (leaf 141303419363565))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 135805995344051) (leaf 138005018599603))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576181) (.fork (leaf 139104933028069) (leaf 139104933028053)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 1238016210652010589123188785268)) (.fork (leaf 4424181) (.fork (leaf 136905775538391) (leaf 136905775538359))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 136905775554793) (leaf 136905775456473))) (.fork (.fork (leaf 136905641238745) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4456953))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4555257) (leaf 4588025)))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163771))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 4489723) (leaf 4588027)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4465183))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4588029) (leaf 4432411)))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (leaf 141304224686305))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1515577) (.fork (leaf 1564735) (leaf 1581121)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 98416021889041) (leaf 99515533533201)) (.fork (leaf 137998441078801) (leaf 138000454344751)))) (.fork (.fork (.fork (leaf 100617461096501) (leaf 138000991215671)) (.fork (leaf 138003004481621) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 12080734260)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 14227767307)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 24 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 98965710602256)) (.fork (leaf 105562780467216) (leaf 131951059927056)))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 17046855806) (leaf 139648178307096))) (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 14227767331) (leaf 16107044899)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),(jointC h 4 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 62 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 7 0 62 0 (by decide))⟩,⟨(jointC h 8 1 62 0 (by decide)),(jointC h 11 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107462768) (leaf 17046683683)) (.fork (leaf 17046986878) (leaf 98967723868206))) (.fork (.fork (leaf 116559910174766) (leaf 131953073193006)) (.fork (leaf 139649654702126) (leaf 105565196386356)))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 131953475846196))) (.fork (.fork (leaf 139650057355316) (leaf 13087801408)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 62 0 (by decide))⟩,⟨(jointC h 16 1 62 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 62 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 62 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123158187999296) (leaf 131954281152576)) (.fork (leaf 138551351017536) (leaf 139650862661696))) (.fork (.fork (leaf 14227767363) (leaf 16107044931)) (.fork (leaf 16913031292) (.fork (leaf 17046683715) (leaf 17047249022))))) (.fork (.fork (.fork (leaf 139651399532616) (leaf 139651667968076)) (.fork (leaf 123159127523406) (leaf 131955220676686))) (.fork (.fork (leaf 138552290541646) (leaf 139651802185806)) (.fork (leaf 123159530176596) (.fork (leaf 131955623329876) (leaf 139652204838996)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 47 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),(jointC h 31 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 32 0 62 0 (by decide)),(jointC h 32 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 62 0 (by decide)),(jointC h 37 0 62 0 (by decide))⟩,⟨(jointC h 38 0 47 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 38 0 62 0 (by decide))⟩,⟨(jointC h 41 0 47 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123159664394326) (leaf 139652339056726)) (.fork (leaf 131956428636256) (leaf 139653010145376))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 139654889193596) (leaf 2236427)))) (.fork (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2465803) (leaf 2629643))) (.fork (.fork (leaf 2727947) (leaf 2744331)) (.fork (leaf 2891787) (.fork (leaf 3285131) (leaf 3514507)))))) :=
  ⟨⟨⟨⟨(jointC h 42 0 47 0 (by decide)),(jointC h 42 0 62 0 (by decide))⟩,⟨(jointC h 47 0 55 0 (by decide)),(jointC h 47 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 55 0 61 0 (by decide)),(jointC h 55 0 62 0 (by decide))⟩,⟨(jointC h 61 0 62 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3743883)) (.fork (leaf 3940491) (leaf 4071563))) (.fork (.fork (leaf 4137099) (leaf 18858770448)) (.fork (leaf 21543125008) (leaf 23690608656)))) (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 34159591440) (leaf 2301987))) (.fork (.fork (leaf 2433059) (leaf 2465827)) (.fork (leaf 2629667) (.fork (leaf 2727971) (leaf 2744355)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2891811) (leaf 3580067)) (.fork (leaf 3678243) (leaf 3743907))) (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 4137123) (leaf 4169891)))) (.fork (.fork (.fork (leaf 19932758062) (leaf 20738064430)) (.fork (leaf 23690854446) (leaf 32280789038))) (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 28925394996) (leaf 30133354548)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩,⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 17516986432) (leaf 18322292800))) (.fork (.fork (leaf 18859163712) (leaf 20738211904)) (.fork (leaf 22348824640) (leaf 22483042368)))) (.fork (.fork (.fork (leaf 22885695552) (leaf 23019913280)) (.fork (leaf 23691001920) (leaf 28925493312))) (.fork (.fork (leaf 31072976960) (leaf 31475630144)) (.fork (leaf 32280936512) (.fork (leaf 33354678336) (leaf 33891549248)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩,⟨(endpointC h 31 0 47 1 (by decide)),⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34159984704) (leaf 2236483)) (.fork (leaf 2302019) (leaf 2433091))) (.fork (.fork (leaf 2629699) (leaf 2891843)) (.fork (leaf 3678275) (leaf 3743939)))) (.fork (.fork (.fork (leaf 3776707) (leaf 3940547)) (.fork (leaf 4071619) (leaf 4137155))) (.fork (.fork (leaf 4169923) (leaf 19932971080)) (.fork (leaf 33354743880) (.fork (leaf 19933020238) (leaf 21543632974)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859327572) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 23691165780))) (.fork (.fork (leaf 30133616724) (leaf 32281100372)) (.fork (leaf 33354842196) (leaf 19933085782)))) (.fork (.fork (.fork (leaf 33354858582) (leaf 34160164950)) (.fork (leaf 18322554976) (leaf 33354940512))) (.fork (.fork (leaf 33891811424) (leaf 18322686064)) (.fork (leaf 19933298800) (.fork (leaf 20738605168) (leaf 21543911536)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 11 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩,⟨(endpointC h 47 0 7 0 (by decide)),(endpointC h 47 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 59 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 19 0 (by decide)),⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133846128) (leaf 32281329776)) (.fork (leaf 18322784380) (leaf 21544009852))) (.fork (.fork (leaf 26912718972) (leaf 30133944444)) (.fork (leaf 32281428092) (leaf 33355169916)))) (.fork (.fork (.fork (leaf 18322800766) (leaf 18859671678)) (.fork (leaf 19933413502) (leaf 20201848958))) (.fork (.fork (leaf 20336066686) (leaf 20738719870)) (.fork (leaf 21544026238) (.fork (leaf 22080897150) (leaf 22349332606)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 7 0 (by decide)),(endpointC h 62 0 11 0 (by decide))⟩,⟨(endpointC h 62 0 19 0 (by decide)),(endpointC h 62 0 21 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 22 0 (by decide)),(endpointC h 62 0 25 0 (by decide))⟩,⟨(endpointC h 62 0 31 0 (by decide)),⟨(endpointC h 62 0 35 0 (by decide)),(endpointC h 62 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22483550334) (leaf 22886203518)) (.fork (leaf 23691509886) (leaf 26107428990))) (.fork (.fork (leaf 26241646718) (leaf 26912735358)) (.fork (leaf 28926001278) (.fork (leaf 29328654462) (leaf 29462872190))))) (.fork (.fork (.fork (leaf 30133960830) (leaf 30670831742)) (.fork (leaf 30939267198) (leaf 31073484926))) (.fork (.fork (leaf 31476138110) (leaf 32281444478)) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670)))))) :=
  ⟨⟨⟨⟨(endpointC h 62 0 38 0 (by decide)),(endpointC h 62 0 41 0 (by decide))⟩,⟨(endpointC h 62 0 47 0 (by decide)),(endpointC h 62 0 1 1 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 2 1 (by decide)),(endpointC h 62 0 7 1 (by decide))⟩,⟨(endpointC h 62 0 22 1 (by decide)),⟨(endpointC h 62 0 25 1 (by decide)),(endpointC h 62 0 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 31 1 (by decide)),(endpointC h 62 0 35 1 (by decide))⟩,⟨(endpointC h 62 0 37 1 (by decide)),(endpointC h 62 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 41 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩,⟨(endpointC h 62 0 55 1 (by decide)),⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 4374789)))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 18143619719177) (leaf 57729259741193)) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 4210959)))) (.fork (.fork (.fork (leaf 4260111) (leaf 4342031)) (.fork (leaf 4374799) (leaf 18143082831881))) (.fork (.fork (leaf 79716807745551) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)))))) (.fork (.fork (.fork (.fork (leaf 48933971894293) (leaf 4325653)) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023)))) (.fork (.fork (.fork (leaf 4325655) (leaf 4342039)) (.fork (leaf 4374807) (leaf 693292364427837485998026162184))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (leaf 85214231748619)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4374811))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4325661)) (.fork (leaf 34636696870927) (.fork (leaf 18144022437905) (leaf 35736342749209)))))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 18143888220177) (leaf 53328528777241))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 70925010083873))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 727958917284696619459446849542))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) (.fork (.fork (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882))) (.fork (.fork (leaf 4309291) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4227373) (leaf 4309293)) (.fork (leaf 4358445) (leaf 34637770743847)))) (.fork (.fork (.fork (leaf 25841409253391) (leaf 34637770743823)) (.fork (leaf 96211495673899) (leaf 34637770711055))) (.fork (.fork (leaf 96210421866511) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)))))) (.fork (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (leaf 63225610018867)))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4358451)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 100609005248535)) (.fork (leaf 31339772813353) (leaf 35737953558569))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 31339638497305)))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023577) (leaf 34638576050203))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 35738356244535))) (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4325695)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4292929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 46734412128261) (leaf 44535388905541)) (.fork (leaf 47834058006599) (.fork (leaf 43435608825863) (leaf 56630687899719)))))) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 47834057990151)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (.fork (leaf 4260167) (leaf 57729259987013)) (.fork (leaf 57730333810761) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 4276553))) (.fork (.fork (leaf 4342089) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (leaf 4342091))) (.fork (.fork (leaf 4391243) (leaf 59928820162635)) (.fork (leaf 51132458688581) (leaf 59928551710789)))) (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 4227405) (leaf 4292941)))))) (.fork (.fork (.fork (.fork (leaf 4391245) (leaf 52232104534087)) (.fork (leaf 52232104501263) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)))) (.fork (.fork (.fork (leaf 4260175) (leaf 44535523156041)) (.fork (leaf 53331750412365) (leaf 44535523155985))) (.fork (.fork (leaf 53331750412361) (leaf 44535523123217)) (.fork (leaf 53331750412305) (.fork (leaf 53331750395977) (leaf 44535388905489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750395921) (leaf 53331750363153)) (.fork (leaf 831958574674898568059919368264) (leaf 4292945))) (.fork (.fork (leaf 4309329) (leaf 4342097)) (.fork (leaf 4391249) (leaf 50033618231379)))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)) (.fork (leaf 836910939368709852820780105746) (leaf 4243795))) (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4391251) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557165278745624596)))))) (.fork (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 52232641470535) (leaf 52232641372183))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)) (.fork (leaf 48934106603593) (leaf 48934106603545)))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 53332287332425))) (.fork (.fork (leaf 53332287332377) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 53332287234073) (leaf 66526963769369)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 50033349713947) (leaf 67626072694811))) (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (leaf 51133398294605)))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725718605901)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 861672762837928402911926779932)))))) (.fork (.fork (.fork (.fork (leaf 70926889394269) (leaf 4227421)) (.fork (leaf 53332690034775) (leaf 53332690034767))) (.fork (.fork (leaf 53332690001999) (leaf 53332690001951)) (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150)))) (.fork (.fork (.fork (leaf 4260191) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4227425)) (.fork (leaf 4292961) (.fork (leaf 4366867) (leaf 4391265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801751228515) (leaf 876496006111077417330701516834)) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (leaf 4358501) (leaf 57731273482279)) (.fork (leaf 56631493189671) (leaf 66527500754985))) (.fork (.fork (leaf 57731273269289) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 891386950410734484999266664520)))))) (.fork (.fork (.fork (.fork (leaf 4309353) (leaf 4358505)) (.fork (leaf 67627146567755) (leaf 59930564993069))) (.fork (.fork (leaf 68726792233005) (leaf 4334095)) (.fork (leaf 64329148555347) (.fork (leaf 64329148555315) (leaf 65428660183123))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727329415221) (leaf 68727329300565))) (.fork (.fork (leaf 68727329169461) (leaf 70926621122665)) (.fork (leaf 70926621024345) (.fork (leaf 4301323) (leaf 68727732068443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (leaf 68727732002875))) (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (leaf 137996964552763)))) (.fork (.fork (.fork (leaf 70926889607285) (leaf 70926889607277)) (.fork (leaf 940910596906454227163330347068) (leaf 4268551))) (.fork (.fork (leaf 4292989) (leaf 4235779)) (.fork (leaf 70926889590849) (.fork (leaf 70926889394241) (leaf 70926620958785)))))) (.fork (.fork (.fork (.fork (leaf 950815326183454877938036244544) (leaf 950815326183454880137596502080)) (.fork (leaf 950815326183454880137596502112) (leaf 4227457))) (.fork (.fork (leaf 4292993) (leaf 4358529)) (.fork (leaf 4391297) (leaf 74225961426947)))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 81922811273347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (leaf 78624276406403))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 965653078595662189055595044870) (leaf 110510650499207)))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 970605443289509498214958530568)) (.fork (leaf 4424073) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))) (.fork (.fork (.fork (leaf 4456847) (leaf 4571535)) (.fork (leaf 88520417992841) (leaf 88520417943569))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (leaf 4424081))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)) (.fork (leaf 4440469) (leaf 4473237))) (.fork (.fork (leaf 4571541) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (.fork (leaf 121506840682651) (leaf 121506572230805)) (.fork (leaf 105014166282395) (leaf 122606352326811)))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 1030033818471898054197563752480))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 141302345244833)) (.fork (leaf 4424097) (leaf 4571553))) (.fork (.fork (leaf 124805644050563) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 99517413499013)))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 100617059360903)) (.fork (leaf 105015642808487) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4506027) (leaf 4555179)) (.fork (leaf 103915460059181) (.fork (leaf 130303739125805) (leaf 97318390243373)))))) (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 131403384971407) (leaf 131404458745903))) (.fork (.fork (leaf 131403384741935) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064685864255900868649226977326) (leaf 106114751783085))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (leaf 100617462112307)))) (.fork (.fork (.fork (leaf 102816619585587) (leaf 101717107974323)) (.fork (leaf 134702591025331) (leaf 134702322327605))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))))) (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4571573) (leaf 135802505322675)))) (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 106115691389111) (leaf 136905775063223)) (.fork (leaf 106115288719541) (.fork (leaf 136901614297269) (leaf 136902151184567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 138001528610971)) (.fork (leaf 138001260044443) (leaf 106115557187757))) (.fork (.fork (leaf 103916399665325) (leaf 139100906021037)) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 106115691405495))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 141300197744801) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020))) (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 4424133) (leaf 4473285)))) (.fork (.fork (.fork (leaf 4538821) (leaf 4587973)) (.fork (leaf 113812943986823) (leaf 118210990497927))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 4456903)) (.fork (leaf 4538823) (.fork (leaf 128107668906181) (leaf 119310502109321)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4587977) (leaf 120410416455883)))) (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003))) (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (.fork (leaf 4538827) (leaf 4587979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 131405666967751) (leaf 122609439695047)))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 131406606491851)) (.fork (leaf 122609439694991) (leaf 131405532717199))) (.fork (.fork (leaf 131406606491847) (leaf 131405532684431)) (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462)))))) (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 4489679)) (.fork (leaf 114912858317001) (leaf 123709085573325))) (.fork (.fork (leaf 132505178595533) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132506252353743))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (leaf 114912724066449))) (.fork (.fork (leaf 132506252353741) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 120410953392339)) (.fork (leaf 133605092925651) (leaf 134705007206597))) (.fork (.fork (leaf 121510330671189) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)))) (.fork (.fork (.fork (leaf 136905641107669) (leaf 136905775325399)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389)))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 123709890978005) (leaf 123709890977997)) (.fork (leaf 121510733455565) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)) (.fork (leaf 1178586625400023222798062420060) (leaf 141304224555229))) (.fork (.fork (leaf 4424157) (leaf 123710025195735)) (.fork (leaf 123710025195727) (leaf 123710025162959)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4456927) (leaf 123710025212121))) (.fork (.fork (leaf 123709890961569) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)))))) (.fork (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4456929))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (.fork (leaf 4588001) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 128108474425541)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)) (.fork (leaf 135805726941411) (leaf 131407143526567))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 141303956250857)) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 132507057873069) (.fork (leaf 130307900154029) (leaf 132507057823917)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127393965) (leaf 132507192090831))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 132507191861423)))) (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4456943)) (.fork (leaf 132507192107241) (leaf 141303419363565))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 135805995344051) (leaf 138005018599603))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576181) (.fork (leaf 139104933028069) (leaf 139104933028053)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 1238016210652010589123188785268)) (.fork (leaf 4424181) (.fork (leaf 136905775538391) (leaf 136905775538359))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 136905775554793) (leaf 136905775456473))) (.fork (.fork (leaf 136905641238745) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4456953))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4555257) (leaf 4588025)))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163771))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 4489723) (leaf 4588027)))))) (.fork (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4465183))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4588029) (leaf 4432411)))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (leaf 141304224686305))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1515577) (.fork (leaf 1564735) (leaf 1581121)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 98416021889041) (leaf 99515533533201)) (.fork (leaf 137998441078801) (leaf 138000454344751)))) (.fork (.fork (.fork (leaf 100617461096501) (leaf 138000991215671)) (.fork (leaf 138003004481621) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 12080734260)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 14227767307)))))) (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 98965710602256)) (.fork (leaf 105562780467216) (leaf 131951059927056)))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 17046855806) (leaf 139648178307096))) (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 14227767331) (leaf 16107044899))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107462768) (leaf 17046683683)) (.fork (leaf 17046986878) (leaf 98967723868206))) (.fork (.fork (leaf 116559910174766) (leaf 131953073193006)) (.fork (leaf 139649654702126) (leaf 105565196386356)))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 131953475846196))) (.fork (.fork (leaf 139650057355316) (leaf 13087801408)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496)))))) (.fork (.fork (.fork (.fork (leaf 123158187999296) (leaf 131954281152576)) (.fork (leaf 138551351017536) (leaf 139650862661696))) (.fork (.fork (leaf 14227767363) (leaf 16107044931)) (.fork (leaf 16913031292) (.fork (leaf 17046683715) (leaf 17047249022))))) (.fork (.fork (.fork (leaf 139651399532616) (leaf 139651667968076)) (.fork (leaf 123159127523406) (leaf 131955220676686))) (.fork (.fork (leaf 138552290541646) (leaf 139651802185806)) (.fork (leaf 123159530176596) (.fork (leaf 131955623329876) (leaf 139652204838996))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123159664394326) (leaf 139652339056726)) (.fork (leaf 131956428636256) (leaf 139653010145376))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 139654889193596) (leaf 2236427)))) (.fork (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2465803) (leaf 2629643))) (.fork (.fork (leaf 2727947) (leaf 2744331)) (.fork (leaf 2891787) (.fork (leaf 3285131) (leaf 3514507)))))) (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3743883)) (.fork (leaf 3940491) (leaf 4071563))) (.fork (.fork (leaf 4137099) (leaf 18858770448)) (.fork (leaf 21543125008) (leaf 23690608656)))) (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 34159591440) (leaf 2301987))) (.fork (.fork (leaf 2433059) (leaf 2465827)) (.fork (leaf 2629667) (.fork (leaf 2727971) (leaf 2744355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2891811) (leaf 3580067)) (.fork (leaf 3678243) (leaf 3743907))) (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 4137123) (leaf 4169891)))) (.fork (.fork (.fork (leaf 19932758062) (leaf 20738064430)) (.fork (leaf 23690854446) (leaf 32280789038))) (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 28925394996) (leaf 30133354548)))))) (.fork (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 17516986432) (leaf 18322292800))) (.fork (.fork (leaf 18859163712) (leaf 20738211904)) (.fork (leaf 22348824640) (leaf 22483042368)))) (.fork (.fork (.fork (leaf 22885695552) (leaf 23019913280)) (.fork (leaf 23691001920) (leaf 28925493312))) (.fork (.fork (leaf 31072976960) (leaf 31475630144)) (.fork (leaf 32280936512) (.fork (leaf 33354678336) (leaf 33891549248)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34159984704) (leaf 2236483)) (.fork (leaf 2302019) (leaf 2433091))) (.fork (.fork (leaf 2629699) (leaf 2891843)) (.fork (leaf 3678275) (leaf 3743939)))) (.fork (.fork (.fork (leaf 3776707) (leaf 3940547)) (.fork (leaf 4071619) (leaf 4137155))) (.fork (.fork (leaf 4169923) (leaf 19932971080)) (.fork (leaf 33354743880) (.fork (leaf 19933020238) (leaf 21543632974)))))) (.fork (.fork (.fork (.fork (leaf 18859327572) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 23691165780))) (.fork (.fork (leaf 30133616724) (leaf 32281100372)) (.fork (leaf 33354842196) (leaf 19933085782)))) (.fork (.fork (.fork (leaf 33354858582) (leaf 34160164950)) (.fork (leaf 18322554976) (leaf 33354940512))) (.fork (.fork (leaf 33891811424) (leaf 18322686064)) (.fork (leaf 19933298800) (.fork (leaf 20738605168) (leaf 21543911536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133846128) (leaf 32281329776)) (.fork (leaf 18322784380) (leaf 21544009852))) (.fork (.fork (leaf 26912718972) (leaf 30133944444)) (.fork (leaf 32281428092) (leaf 33355169916)))) (.fork (.fork (.fork (leaf 18322800766) (leaf 18859671678)) (.fork (leaf 19933413502) (leaf 20201848958))) (.fork (.fork (leaf 20336066686) (leaf 20738719870)) (.fork (leaf 21544026238) (.fork (leaf 22080897150) (leaf 22349332606)))))) (.fork (.fork (.fork (.fork (leaf 22483550334) (leaf 22886203518)) (.fork (leaf 23691509886) (leaf 26107428990))) (.fork (.fork (leaf 26241646718) (leaf 26912735358)) (.fork (leaf 28926001278) (.fork (leaf 29328654462) (leaf 29462872190))))) (.fork (.fork (.fork (leaf 30133960830) (leaf 30670831742)) (.fork (leaf 30939267198) (leaf 31073484926))) (.fork (.fork (leaf 31476138110) (leaf 32281444478)) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,26611551472501694385986224773140484,186104251986542214890497141950568992773,186104251976636276724538841696007622663,186104251986539797038821883895200616457,204715715923834479875035254791665913870,26611551468874179003327384360587279,22717804197570936019325552790081554,1677031148742581712167152302959373020729363,2795589178279578608743152335584827031729545696354209435671,43567507215594198805125342282715161,38944762041267400733681391961640988,42512821916204311943080085215842333,180786690887057399296261375476134842401,32886730854116157514563312765433374896712696565798,40161567950068951842328705229721645,38944762046103104174287087970193457,22068687851214777970012097658523701,43567269502090665129625028923592760,31235564463070449511865100141695033,4753999269073820604872522731580,180786691055414826934773596026428461117,180786691055414826935007800800579948607,180786691055417244786286724495748370497,3169205089899514502266808700994,143085244483,147387617356,146314006610,139865002067,310730685878882878553591893,140938743894,3347527697054309484932488564823,146311647322,42918648374063510722972253082226780,3288099321908733349556975439966,3268289863133344097525284802655,26854801702185222375792807223038049,37930991825220477128803,310731423911032702999990372,35537218112854736354894710077853797,329668097554835392535778668967513034856,2206991148294064896001969964121238533673771585601999573097,40648345780556591932503439260586091,25962752021863400093065534578921584,25962752094399687139706233443356785,1644360053834124851057981014944967000494197,265862232723678548598829126245079847033,186104252075671479867369263687937560698,43162096766047774152942870219264123,43242750948432238402841872903016573,180786690857339584946068513693184036990,41216362200273177273388948142854273,25962722349988821341376621411569806,32454242362093741088905258800255123,2911758290802637286683556647060,760349891013496714025773096096321950924712764856275095,40242836246231324739646833957539992,4437082994599965164110731022491,36348465030176330186136438178844829,760341120219373510069379499691123885335545539798700191,2341300881777161219535163002771723456516261,38944762046103104066176506045403303,149533593768,337644439194159096572332202881644892329,7405832655303098032860190200639126858159774909499028279467,22068687848796335998934887491473582,41657524977320113908159717963498964063937754140850,3961659608259324773984574607541,35374632025900666463176820036079799,32778889669976225331238991000703163,329669314529129430118844100839923421373,329669314529127012267078770800868200638,44542568424457712653901311507501248,3424329589804749168920475707445030308054542324329608958339328795054285,204715715923870748239973569215937515727,4555904682500627811459051950288,2693952182760441666778899550420,329668097554835392831448998308226797782,364893693692595524530553202105858855128,4476666848432088471460024291548,35537218114064400044272287634624733,24502874109260193320881697697501407,5031294213457524220588436394208,3486193907448872446047302979809,110356576607101797108096338200095887757124739272936,26936099741556029352577140663914732,1481004570367263352856031381048371540398317,277164646208504581633241119148331700462,180786690877146625427060612515202601199,180786690887057403723516010550748516596,362235237938739197499084771006273753336,42837340469862738669863241236418813,43486615319706200879726026239840512,364229079932416571308440481596694270212,366887535923986403054248095717254959365,45110396607160740651623352146137352,45110475893359959425771834543509771,45434994447018386152554990564086028,138790015245,138791981326,41944676733798531495709248820711695,139865985297,42269195287456958222492404841287954,145238626579,359576781709455861038937973864737476884,359576781947169365753277156885713064213,146310598934,146312368407,362235237701025692784745587985298166041,44218049870799285927118155486925082,140937826587,140938350876,140939399453,140939727134,42593713841115384949275560861864223,142011306273,142012092706,142013403427,142014189860,42918232394773811676058716882440485,5239090400952726481165407818022,42918707850803954107855503203832103,143085310248,143087145257,143086883114,143085048107,143084982573,143086948654,144159052079,144158789936,144158724402,144158986547,144159576372,147385389365,147386044726,147385913655,147384340792,148457951545,148461097274,44867086978116139380684467528077627,44867007691916920606535985130705212,149533462845,149531693374,149534314815,149533397312,370210605913448692736507613367955820865,150607008066,150606614851,150605435204,150605959493,150605369670,150605566279,372869061667305019767976044467540922696,372869061905018524482315227488516510025,42269848960903835281478738002481482,42918886068220688735045050043633995,43243404621879115461828206064210252,43567923175537542188611362084786509,127616597381139409817474135336864092494,42837994143311386508185462827782479,41863963074673623860926996015354192,43162037289307330768059620097659217,8762595218031459531729805416698194,8762595218031459531729811590746451,168822178868777292876783065939612930388,43163225779453746131677400647471445,168827858498169851994921370342022844758,168828020777256139983637985154167935319,44461379309302662587322272380752216,45110416416619516040888584421904729,19148456740462739700920826275926362,44218069680258061298283212308615515,25963197756440607443559670334099804,26936753373896771997326899487871325,37159692081219635016118158491750750,36672854840490146402280107889758559,2931508511770125558515583160672,2931520601028285667213412929889,37159692081219339868212979138924898,4555910727129671834804542804323,32291636424574613711617968346075492,3169281252668872081673844429157,4437086614293784211702045217126,4437086614293820249297304686951,3486193907448908483642562449768,3763492480381300689683561189737,3486156430305742534773857849706,3486193907448908474844321943915,2674044787859293618926168248684,216680227991626147812073671582868935021,4753961791930654664802058637678,4753999269073784576075503767919,3327718239459457803828834079088,4516285764802221305012859179377,4516285765982939033117443494258,4516285765982939033116906623347,3307908780684068547398021353844,3307908778618033211142551572853,2753282622960706511864854679926,3466384448673483194015612342647,2733473164185317259833700913528,4991683760158784831759117455737,4991683760158820860556136419706,4952064842608042356492755145083,2931567749578026538715247284604,2931509719957967308410813944189,3248480404358026903089242706302,3248480404358026903088705835391,3446574990340905884939637887360,3347527697054273456135469601153,4714380351965818014969986158978,5031297842006212819711761977731,4991675297235325671585865273732,4991683760158820886948710453637,4991683760158820886944415486342,4991683760158820886948711502215,4516285765982939033117445460360,4575694797429831507103957062025,3565412400770423373424914338186,3288099321908733349558586053003,3288099321908679299764377227660,4555904681762703998716461060494,4555904683533645479585176228239,4753999269073820613670764810640,4753999269073820613670763237777,4575714142308998702819847901586,4753999269073820613668615754131,3803107770711970567280909095316,4892646137688395506226247963029,4120096588261364548656664416662,4120135273887592216790255014295,3882421773158037992859834126744,4714346501600092891192249684377,4734189810298395324043813130650,4437086614293820240499064181147,4437086614293820249297305211292,4437086614293820249295157203357,3803107770711970567280908046750,3803107770711898492090389107103,3169281252668908119269104423328,3307908780684086572791647113633,3307908780684086572792722690466,3149471793893482829642153791907,2674006099871630507778622296484,4555904683533591429792578015653,4555904683533645479586786840998,2931567749577900431328611144104,2931567749578026538715785073065,2931567749578026538715784155562,2931567748397308810611199840683,3248461060364195340917863092653,3248480404357900795702069694894,4496476307207549781085215986095,4476666848432160529054062219696,41216362206317068411627154429088177,24014927634359034497631122274652594,36348613611995264012428742509990323,36348613544294680262278551577203124,305740695368295163999969028906449015221,4555904684271605314527447880118,220668399459958907385740074008964403639,41216391921713714539212265485668792,2931530272877618485211369181625,26936277996459205673996728802873786,220665883688486002845391156707193164219,26936278003712760627722096963097020,40891873363220765035519318435795389,760336735714396183146176058533612754111600567121285566,116933601584033242607104381085009596091044570010047,760346967296467520820031565527300628196470016733811137,4549711394572603867728902718383357571207631299,26611551472501989533895802172477892,26611551472501989515868194491077061,35374939035030261663501614721929671,354244615838900883189965544579389297097,36997412994932974555177245632369098,38944771949623418457329287430148555,37321971167508361692587715123876300,1481023850745019859579198114395175669469646,108163253709872121097190598311940256327146248868304,7239232804119049745371730425634590856876680098575943128531986326589914,37321812696675042520708286523019740,37321812696675042628810070742700510,372203474579307724337596985681841820128,3479275619725248328983523385117586881175982562,12163171762660447947238513916862617852124649401321390510564,38944762012251852933385782236811749,329669314529127008725412001644814012902,163707363415856724000925370810305104239307542401513,212690516020761455292052988652118086123,38944762012252295673273344550506989,2874788520043643710325391624171279861748206,27098388731365660535821866190967279,2989209139297966947522438753201266093920752,2983764625646537728249396515536126483567090,36348613544293942338457013966606836,3054543353746787132507406677828165590520310,285799435537612702230394078295844393463,2880193821469335973430541766318724724396536,37240900967143111301280301044535801,25962752094399687139712835882324474,40891873363221060489695665292317179,92815524264696251105940103136656757633790423011837,38944762046106646003185838929744382,26611551471292768566362798702072319]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 134071237366965097308054297520476422334440547200535589160014378448217593382648147478908537690794610640039609528606220615274318447153439098548060150372188447839412097045898848985907499304172563659610413225695789273648471343799050374974103126954720390455870720475162925122854347533340355834982621790367302417928105288038416305272621940884409497119125552510571826549375219379706042691423606258376803018851150544924291635755108616113700128610802376179195494547126870909591990969706635841588998563117387515219241526458925796069971674207931894672566650935626353510288794955240822052306020487484949412342779458652992324987742161376815485674581438911683224261735667849254608993318686518294141414860055448512632387895911089951973404111996391211631996707578790862747659528115372941466542373422120099862734478259324333009556452736889478446374722427121240195390264189360410832750628806024463987326050813019185653356713490875661383131753398451434317813192276345701357599444919114076625566571680921539577611796808924398311331176909998576618576981029397948013603315150841484672984050698131839281004943253407122073410043110453146502975749889983842433463497595005549476997528994944218317391782511187157819907994835264917213313711681565892975076078400591403079727975427167767314028044233066880229636887498785875290938558930793848385906790632268184524024249542651538753947114535980430413330226704511155573862640311388274012928270517959829851458344050832999418666758706891024589575447637214645844590862953403310217337789063216596922719127179665399723550200445811824918072169010142417236387373393147314031372556486962073182000831081027680876890196733359798876197376195446376515717612253303154104155645781168387173501794652938852958085462188491597508441292718813600973870140273733820043627818243911183898857979932162488378688655383347624006535049891147762928385910565537298671135738814496319567928649715101118209619021412128880226988829875314522204018402862848904147734094546409711729347770176239598355156956606744405628353112421257922619449319285371114464384751579075504426643567569932497838824448094640652567115183581534957264907547436391755072370784554690115145105923282737496510308452600496531122456553653820449151894440644254829114870472834539630291617137246582573977342691209630879656889812024206195446397757095834173985565699041068534478405914562513261650469096110689262734954667161347599487011784889965543531151152085190072993863488369990741536854789113928289767623085335821923679231264283508457638242357049117264663842658769198790997764933197642232258173923309737830332794893200376393449774493413701309955518733410388378480534886421241031785057365316958406914150466151730383368870655947206429815741083266248238713966326496754731213673690970240341278100414912105173294093794613682908132615786529291251468103553480433245133587354841344227348503816206178070361382518209280491507395478885976037839220201767331935474341722893193225305826336313881612099917361651745465963513580052680211762748869347887897916222334104621228406559105568622134835780809311148250723613527776997265281655659787602548659854276417120995261970478116164266559471529321254847336933925475286212146055791733067900716608401969879548520279183477515472046033717523098542453927504714134125541239274301534927695295616532616538532152860124585499926351270088177938224911675370058938499378812853995380523592565192069827273811818833213352848735269336474170701282906104231499591036396436713860984784734406869254783967388849678057478047003902065913961414523875955648603433756994434523416343059326934646971814997109195939070496349051027852794778001782620633436831286282315859330910529335220885787723971211682901883860922406307320711258976538671807806136248166500803487712600402648222692174130460898105977752417032758891984235891136638769268490782173225162843316742783084310062695683152287578174246830423574466310295447238090812785965155733695490875779953571549393170888489970219857114112938026986316961263695616572104515479016307102631324105274152853609114848332694668513298015411529627406609470524469765401845182288586059487654166228803476281716518058170963112330532226602507553718273080967138686965575214299537160297760922658949584669700597290630012268552399816184494304351928999149197251974890228397315631575614762857679619766350222786836628504607133940196861265898970156791763700182)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [26936109651121710621469840138179074,26611383109028836191610010159288837,204715715923870747649659740058528387594,41216391921715633288841700593537549,37322139533397595678552304642298383,3005542694857550762757587873009091034944019,27098388731365070240011506680107540,36997581374121130480728698708562454,372204042546194121397460360335843201560,37322139518890485843187749662102046,751327671079381300143742187551609514912241527158018591,418008179563336754950061600654620454805467881349522826173744091682,180786690887019922300633359198328099364,5031294214637899650934769095206,3666789717468756055520180534594975302442822852179804280407148453794347,11240909647793338245559957897831933917141209644,92815345891389804112379482192337837721043246977581,36997412994933269703073611443835438,341258444614200906683808091031364788934652587824747057,2373973971095984761285114265297955621311026,268524664176451282985383825773166531124,38944762046103104048166506657518140,6228786307182565075845311304769719412675682133601303859776,2901980534962489597410538748409165874565697,4555925234239507208155616023107,41216391921714895220887385137386053,36348613544294532688325962169225799,329669314529129426429441249515931177545,2700651025271695116664775025046064295481931,1742442458414731581779862038066639269794386,28558593474646053191757860644590163,2931530272730134617810258924118,28558593474646200765710439315116632,107672989922924603427946649144337168615704443799778809363173979,180786690877146625427060645501893612124,180786690877146625427060665297129738845,8632008733586200182221908076269739626214034242293094158947,27098388734991847698855393933857381,40242836246231619401088478442164841,2931567750906282192812317610602,3248480404210543035688134414955,24015403015424558925480083706876525,180786690857339584945564070951157764718,36348613611995263976402144514282096,22068687851214777970012093631697521,40891873363221060363568482614940274,200727545010072261828227523482348884596,40891873363216485354801648857944693,329669314529122175530854708355058373239,228784110454203210935100118394420415056516940670098643550024522727299700381776859245220478,341258444614200919313745958197302217302307576102359681,329669314529127008725411999445253886594,40891873363220617479517355325952644,3049094187148236516265884678856758157972101,329669071219445975590504187168913101447,329669314647975300667699457731209990792,329669071219445975590522201567422583433,26611393006504373730557868005102218,862311080207371770828475226045567417779263266879826537581291836045,11330096293040006539402480719477573655202960014,38944762012252443247225932884710031,3248480404358008888690196353681,88431287059663199562113333663126607758584455467666,26611551472501694385977413647635099,1030085803425866628615685378718,92816594765811295166535952710590408283449515250338,28558870779259482215012583921947299,52093929536524157817511,138253991962742876746046859520825103017,760346967697946270602603762683033794519740114804871850,2337505251030925999026462626477,218001829662727834747198721987784577710,26449272401930184010181749831209647,289791500574969112473386972039515607728,289791500535351403996074101564446773938,79197344435,128983942544662694295178733459481759675131256476344,180791640716103037802978328794078909114,26611551483382321910427464744833723,615378959296248039395660478,329669314608361218967827416766899294912,180786690877151461277913056608269046466,269408099157023010857464874322448136472502234062623430,337644682622696886934710375181049500359,3836087548218650282393803440915119821295817417,36997502145959058812132676432302794,269415772397458143863466829732639541073837354066744012,40891873363220765341772897511543501,186104251986539796595883853344057594575,36348583901434321181318742463746770,181245383063859461870383145730450198027520330601176,40891873363221060201438898713957081,36997502145959059028320866741261018,186112527843532957567920328392394937053,24015403000916416018380011912565470,26611551471292030570492455897830112,3169205089899388377286107468514,180786690857339584946068513695331816163,186112527843532962585957180180877546213,2901971893925831704530549098773975979365094,186112527843532957715494280982608220906,24016086405474498940258565040116460,372203474579310141894088338353777873646,2700651024622628291533423876722973665039087,289786957275600183955413390601866613488,4437078158896686718790319641333,2700651024622568841397317967286723029668602,24014927634359181999515119844037372,186112527843532957715656430359866282755,329668746621658105445370254809787536134,24014927625896258540359344638300936,180786690570086717552731123186665788169,24015095995414188626730668753359627,24015016763624011405781651561878285,25963197680277837977869680838185743,186104251956814728986137381747525161744,186112527843532957715061913427611226897,186112527932696081914186200070786126612,3288119872614595078127415235353,24989711416483701102559725712347931,36348613611995264102518327780741916,24015403004542750683297541253534494,41216391921714895004714603023602463,354245183993957794326849152608494523169,180789044280397931634582743388680098595,289791906767859638938543304787067802407,24014897915335315691232747059417897,329669314529122172874523561740882940714,24014917721167018437698118224188203,181245382982185712283525437601411127642498677510956,4555904683533627465186666746670,3049095516376232303599166139747339716334384,348267877318712142683245419468543038258,2983764622806425916699480968589982935487284,1377018815095212671564847581162046186099149934054970165,37322020685109933053746711951348537,351586159847331051444157930458828608315,289791500574969112473224703885473125181,51026487198542791141874726225649425525028707017680995911308094,1524633828094222000490236751289607484871488,180786690570106061398862620982075691841,180781498580257865239828013289903985474,180786691055417244786286724494137725763,12489800319747866627999094504675513152458462020,41468604950067456086857,25962128092829455029901055595909963,28558593473437275036170014327575373,2703702151933648721566110946126,40242836246227044608562604036068175,24015403004542750683273349849846608,162184233775764140360870569237741704018,25962752021862366931282220647486292,24015403000915973224453653729416021,186112527843532957273078714172829602647,196739779833645886687998519554443842393,2931567749135250637747737105242,1524633828094222000489941549310446278021980,204715715834672573900997489475398570845,329669314608361220001169399044191556448,4991675296496897394107794232163,22068687851210498055109441380160356,1481023850745009971775362352316112852751205,40891804034951787901631408023180134,40891873363218994166102640828257127,36997412994932974555168432090944360,2700651025271695116663889076865795320353641,40891873363218994166107038874833770,38944762012252443193167342312887147,59463573977930395829502273920745970164684408445163981651415919,396258745804450297301782611134096843549999051808783005619880911642248740082547,2700651024622568841394661654154507363718004,36348613544294975410161736666747766,3486190280671449630956797825912,92814542933886252825460944645216400648388741108601,180786690877146625427060645504041390970,27341341819169328790467227894780796,5308422302316066243667432838013,329669314529122176121204561909292471166,40891873363218994328232227413595007,4991683760158820860555331113858,24015403025095670316473141196264324,24014927624687332720740317417149318,38944762012252295673268945161786247,40891804034950016888066559675470728,116933333969600480352173641170382078465030152786825,329668097535028352350492895297073058698,957909102869360940312429130533429382574964507863978893,24015403025097441311990608369849230,329669314529127012267511116365095768976,2896650335486922270927977336381814061732753,329669071140206931710737561194981757845,40242806545342525758679089252144024,3169277630613869768457377846171,40242766921589419978316412020593565,34888101777375073651259213396513694,34887487749443295939819111531877279,265862475835275876673440246468148990881,289792231296310772607553017854593471394,26611551471292030678585444024488867,24015403025097441221909818387501989,354244615838900884223001227105633670054,526620921916763863885419640692272907653783934531186136837131604907,923208409788094064445799510613870426216897841039440450599480988592,4753995645838190659735691203505,1524633828094221985981061042709593164649396,24015571384942784033627204668396469,110356576607101794592691302802657426512433333408695,4753999269073820598275452965817,3486193907448872446047034545083,7441366580326738010618409996212678842314710089478284981836557233820609,108527826178030860088886339237051594824322694353868,180786691055414826935007816193742738381,218001829662727834746766376423557010382,36348613616838051020773140957500370,1005799587227802531683960924766967008064160680210863059,37321971167507623768772767603921876,36348613616830967290882857672152022,26936109651121710621469832621757401,36997581374122901314107782398743515,36672854822355668758200520307479516,4753995645838190642141626110941,42269383501496202284133504157651938,200732819238884918937041060379077350374,305743048296170241419773709269246284775,303082807254484881893733984622384092136,4536115777825355249546074100713,27422946905149826026989546490663914,37159692092101738334143883918808043,19148456740462739592814643741037548,1426203646406363384273394832365,21905774902143333542426947486847982,23853123972658047252902510973785071,21905457970150020451226353882207216,203386325559850936588295129537867518961,36835133924361464179372770690438130,36672854840491327065958419338990579,36672854840491326993900825301062644,26773830558788354846927137632523253,40242687689799242252896064964662262,37321862227575093261714969347920887,1807748761591649500166408206646721029510136,26936753379942138965160789619938297,71783180026113715598324720848911569914,71786344200857757136093960369428599803,42918628614172464879400879827031036,4437086614293694133112160031741,367551906622095302360655764483307836414,3169281252668745956693143196671]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2430770325695275985159233724195542269015534281394300893596726336220061920255940485011093178991208823960077512115660197577650990801561125345502364505688450937057784115300921252517562799056607627407488847286147251624732948137739019510504295396577053214527376593486312805139336634901138990815849283381883774213242018148995917505053099268806363619399324138535007855498859714743932931255663075907547170425792310542735817631177274822313128953442858644550787538450035693038538865446682083710052752734141491649396791071520049952194928235323313456750689042335234592575793896442517070474037352539528388619572257948267147700247467495005877865643383367756689300263509570253626527218556884944395637603268879348619659836864681305875382295802736701431377341407257485269936817801024285383976830864339983284166693638508184793306208932018107403814811181001613092051028731981644984063623975496033110202083354510177648959550196261311995904658613595301791042197522858287038027919114700762000639715111310234196366852894666894142057654543507904122934616542830191227012701312285889899574597215147637951522509840337984935770052543387856176091232425965639119935491733167658347589262698784170692640632370246343002493396627036961774050882721863726671885776756325811524507610228091358071989072399222939826540386804238573907773564490187993526836802324210216304293624122603774085374159257595592393340067714561325377964485772382734425650010399369355376701899170754518491147719068115041746633731373499655993172645328500275460854608522416227128940584241515957421998112729458095914438740029189299076399800966327669000610591408207269384468086835837073323458637197160340228307963098266262464749750861640057038145326436538493756364251514530911226102922085291033012845405380013480705272116085161937272624115817599789846465570368750482104549808533415083776646952580780323511124045073775828717779558832072492832462123738120730296884962557512469810208447508739009253649778498595147677302124961813972384501776003372198502719876487710322160111124200403144215440380356024798250758092548616496757339498625714660012509596183389054108725543513829338415259529352380203446202631684335345796564768787682718748354792512416093979983924212812180619435160133785881554390410770906476467204657035427964680385963924934440260379469107222612802431444436567486722113600127628733770043961364804904668264098641838729411151960313908002605488259532064517666693165861338738156407566331208021274232358368083180762764670660480318905163486461969947221905158063473958594777180888970746960022555930750507668420482975528384982992346456543611024400998931314494998361752773302738672535346644717496370997148983389842154364554262802191869349557652086636905071065201729554859502223175604722644507569052895113815435338358085326380109358340349414122647094462622028216402383503071100360365260538265834733951441696007810591630727266718411760244737708932699280861531397145624980725437897180485485646463550849474394379664928967413094287318629372445447961337183388304248529076747147504092083168521247426287640661118230926709424189171108617390096608925261395229609368098031726399729687468961291953130774170610227630863956703002623798689850790391648081331687059295372080593866573145797003599550633389856909723175385764355848078652977448069136344945284755893406373934888370226752941391330152565931254658240207328956251021736912578034670760611710454020612957256944942999035137982199600593774566844527280976170830463090317511416319796971427716857777206221235297199948478783970793216542176727466634250888389753641666907809415866920415502917734854058136658981336979537264552439081681902002217667915404238756095960808725918791860260177618546826518115570964575511826205117588148617430131960606018697842713602892946295976087689415634175526424689467334421658636629090991729099276527057410904600078926924300752028257325768796362358147263755101328287398671168893682085747421409922493921720615524046815289878327987006550052464)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4437082994599965161911707767808,36672854840491326993900826643239937,5159836853209985630387390551042,186112527843532957715494280982071350275,186112527843532957715494258991838794756,186112527843532952992695430557966013445,186112527843532957715440237787079775238,5268813058533514346204580942856,5229169955971864506967905408010,5397713584015876623325587444748,5318272621038750063339484910605,24015403015424558907461287150883855,22068687852418981315028874801878032,3486156430010504537808869266449,3486190280671323510374143104018,3248480405686318590380841636883,92815791955315706860669404624393701683093110199316,24502874146737336648951355551454229,2931508511032147689380639904790,40242766921589124632237455900677143,24015403025097441167866622859056152,24015571384942783979584009139950617,15577564092362419610404890259657754,20608889255036149900346433734644763,20608869445577374511098800090584092,35374988619123491063346348387079198,1524633828094221985981060880573403872105503,22068687872975737888951016173573152,41657524977319446616675792362226858838780171883553,760349891013496713360023352633017666443799748428108834,7258737057852831522156039296966060811118702202773974389796,13471261792859105785240637401434445707944924198,41657524977319448158416254658033963592196535981095,116932263533857536659232071598319016421005533418536,112692759038186976157081186305158818958779754252025966721766441,904032306555553959089378686600246694100966922827076650,64284780507417463853200639732943470172581046641649438681207852,447606166683197760683615782468577704922341420401486074406953391152,330041766593454182076879922,27422946905149825990960749471700019,26773830569670458164952863059579957,8762595218031459423623622881809462,8762981469831269181649889574097975,42918628614172464879400884390433848,44867176101329992963947234995573817,45110396607160740651623356712457274,15745110173908939150254142969809128699843417147,105262583033126436868710354741890553928132723007791325388051517,1604372926958157698836743419768482128931013011853153342,1666118846724368421419410788357719806022721,4753999269073820613670762746947,13248025720973498633100728007591790997198312526,26611363294734209913816903898600529,37159692092102476203906832300872786,28558593473437274946095822220039252,43242939167307185580800907216589912,108524213413721982187621044777635611778373124199520,1524633828094221985981061042702988578690145,24989711405600417246976269611570276,27586176845448406481615040281187429,448747355682316055736098403017985279948270307835584764112741900485056958862444,22123733193708003007256512915451443979694281838,388070205934956382462776433,307104498373771494882153590,2901971893439123215611988925883110001841272,43242770778445114142980012639425657,36348465030176330114072247071151226,307089591692866598755406971,25962752021863399894898354881598588,194752810016266524443935567457752660329108041110660,307102727558389216710104197,180786690887057399443330880924664697991,2765985240126282349265616979947581249819787,194756422780554129666448276952246468671975350015117,289786876145961771415217476801295684750,307098595055344753263907983,2945652996169827547369618292142247283463312,307092691088311704374088849,329669071219445976476470443409854174355,2613538739745662274538548713157635013481621,307098004867629581708170390,307100366086913007689274519,307102727270154442511881368,307100366303112178082124953,307099775971259828217975962,307100366302975838640280731,307099775863050291858773148,307104498445846681106125981,307100366303098983942591646,307102727774482833986688159,307104498661913910103643296,307102727270018103070037153,307102727270141248372348066,307100366086899813549741219,307098004759420045348967588,307099480607159876518810791,37159692092101738279995128829875368,4714346501600092891179362194602,307092691304484486487872684,307102137442643678262072494,36672854840491326939714692990801071,36672854840489556052283616873845936,307100956166387856560231601,307100956238586188086514866,2700649695394632506612532377560599725741235,17841979199965359313391569678112362259917837493,2177975979803427210865569337747048438961334,2613538739745701888620248441083411248321719,1807748759076165208798209970723389540046013,2613538739745701888620100975307372582278337,319035328422428814844518722590063596738,2765985240126282343222758769305511493244100,2482868981214209553226515908608379830277317,337644520363417635294140503757097931974,3005542694857550739783865175578043629311175,8632008733588430256761035918127953055049999841281783895240,2700651025677343308732789910227289700177097,22123733202348796325780761777142902551640151242,168831104307700759727837183830066074829,2482868980565172449537177783648903695307982,12132988410529487845262913324741374078703899855,92815524346369336078631532366491218702825454736592,22123733202348796325759001112389839226495440082,181237622393641339987643193084895137226668874568915,2700651025677343271256385154482122902607060,2482868981214209567732592672272606663415000,20339662694107534856487910726304251674800559321,17841979226549919229089887136296611860237915354,337644520363411592435929861687341356251,319035328382805062181045809542007755996,2613538739745701907964389990706762773566685,329668746621658110020739245842059760862,12533438077971378875272421178090791512704128226,3054543355694136167962090991794786087671012,36997413005813306931700094663300325,22123722304672342468755000945334332343126988006,3288119873500074831258585699560,26936278024267008336379222115620073,4516285765540217175348414256363,116933333969616434252208668891460359412122296521969,7847263242607742227210763747446380634049648053007063192822,329668097535028352202810854116779627768,23417165467027871878199361743218429208247375097,22123733202348796325721523968755524794784814331,22123733202348796325751747114245890524152468732,329669071140206931710863664183571387645,297766625527204496146905902017716163838,354247699230681711719838945666519897343,268524664176445237913509825274187814145,180786690877116401986188154424785016066,32454083870705731396463146419361028,26611551483382469574447648922146053,40891873363218994112033057020744966,34753566388147133282486391280027468435650274914403464480134411,92813383066434274187768421890938442930992943240461,1530005232583052626827539876662878144664848,22123733202348796325760210038209453855670146322,17841979199965359313391569678220470654631023892,2700649696043699287016580255654956723737881,329668746621656897552262067939249231135,4991683760158784831759117423905,337644520363417637064811762051101103395,34753566459996380427636555832741417969961038425321494710162731,36348613582981044431769426878960942,186112527932696078223738353070452774191,2945652996169827547368880404364900391916848,6228819238102832830536411898198665575206750208203872376113,329668746621658110020433045056185177394,1383073047606749506757201025117869106009396,45434915210391619867114362443502901,168829806045311986642802978378218902838,20609265639590651898085404767032631,20609265654098647177176492921984312,20609265654098647285262883978876217,168830211802448826729405326532506195258,20609265660144014235084579724989755,20609315163236851997049376003724604,20609265645636166547960479755932989,168829806045304732054867622475435775294,20609434005480475819603176643237183,168832483491746767561028375376466154816,168832483372904524527501631934532293953,20609265654098499603223903245571395,1370957967805201417163056900149885376535218642663904580,168831509886574236076400662001811330373,168831104238376118413894083522633012550,87986724263554147052811469450415596381845771553090889996047687,165161015038453842420141675051180062746562504562004,2613538739745424582797893724418202455643482,110282352079558660798148320070601124607288627444309111663400295,24799811725169377294695226295236973199939212649,40323946049792628973314624213423474,168831104238376111624879770450149119366,11329932899673703423316431524255264198911104399,329669314529127012709926804134576002453,168830211743020449517901954486183040408,17971703118293585849656297117527537207591327932187401262053686968690772102476491494810,1481023850745009956058883831352976476476827,766335836433770512539970385280456960091512048845460895,136925088326930760595301629074065331617,1640342681017776440533565915322139293612953625637623203,168829806045311983838897879174367057317,1383053771122908542917751762244712368838055,2765985240126282314206768085022545616967080,11330047279750124542545110064304807211750036905,13756446315397729483386849622775692888435250346410595259821,5546274849882225553863759467950,307089591692813817902044591,3424311485036062981489887864416223600185320218293290513146367787275696,4660951431708068002041224570500693242550428085839137556491846541971284933950290875166443797684121893561538046,19472222539516910777862457460823551]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 133046098496966191625264416156815959151820142880675711973339538535026939980720427707967759994599417854179744547136339102305893917586139529272097808158454033019251912194142571237931900313730895311801289193501374481699243938675965439409543709736623728665233392319320955993306112781017100417951618326388030081357101288595038189339876427643036551818963096263328539648376551332051656045884271973692691983944437803015720930953655860307900322278298537314100575822969927721675851316509968377167464653654701329564360292527427629682904567881889444641250084581849638114115798196308432717383825098616672614960178985807339558933983074217078409907955389293287788842401542463842254660080083357843171193424458534513048223540149114522070524584443824237426714078707049894617390657651612749792143005485628299513467335240978488503249728635796673791170025245588840099483556256443927364608186297894582137298145248552418672274788993477548647576358377946935562312358919262809025990271135641654978303690713833104550274690814104085458058156663818183828530507407675319037423552326218023602500638058085624787442710256024402369603919378295106594847026838950364422359151389925466012123575357369206857831408675507331942275413654867761377432803465625497918704965505791082488210033170190221745141669939492308669388427220441438645875781555698487698774709172637021078398671825953982887937248206520684211782936982776264741647855652830956425038580725733836221730531643958408773878586404715173739704365710498036097013924804235397278305311970194769508849656740742229937707190166154716231811825364927174438734365834829362318207622792696125875260227024291114852018486587514946546671413057659489793832530545602313252736288319110733046392904845178578889122776853114633483955783136703376083837672151450988152746149682760322958375923899051360186475418465888697312493756354370214794792877327907809907422537687181321086840462650526061640423172695532355074281578222935750833667430218358625618201140978740714733764422823021733556131598858356753974891510948020827843476794139631725870102005195800326746549085778703490800207038995117471372988725588084400051949583885109502402523528869488522969069925125856824174609591466869355164273635956626075854828285498104564893633165354010805360068057997258337239856718249831914443087189442033210790876285948581586162836310463413339296735012588486354580189191795885946449088769725627373273833310903873939850491733043247941756806767577699702306794202399068864050568396312737801751982494733099089108918797511356757719591571458246262450595598406721474308970595450469631619218713727675954469129011148253926716536864882454838929141659084275459057109264393074331024286623834683009539741751686352507819524572677570919283301410410953546276735210979835508285873935870814259086716968405545251758729948861698593264390210406885032383872654852816224767938166750719091145030979819632189084695047205071524869725300187996182110117939905682870550136298672430018188028124624903936695411750123181066710548341464700952597190907934164974132171008231217513769215328939668895423167625345568571481620465011908137798659975059631373990645405128905604921805504969160258814828867907259195538355877148574780101826018771745757560016178543158697833403720393085178625199339791736438732301059172361514516875544994991698159421974701084822324225630966129496312400816487506535429440759322245311494115265448383978798912230541172437378052892820174605295793771817317464221298517764396223695948044612074676303925724327727766748996650753103664098165972820441215621238337457670723060659933768325018586556489255259457706724843220692339770068679981129204400365658166894460490360002807317068369966566981196787125267673735456268416598316199780569006337513344817609819844967739956070976880181025609820649015916967842600571892309356145067900550261985073310873123608260750112641196309003240887185039089732233751611657360327829770058)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [19472895988577214853231109479110144,1643333277851200350167818181110087466559919368892454404,12489800319747866528943339180189784691771086341,26505038244037629411324948559545402427540708038050593918657091619359135251,1524633828094221989609609172778783705667271,107069505615490646057029528997785546517995098511407721356564171,2015865205591943638106827291766257961483545649517189783546444962555668339464705746,186104251976636276281600811144864601811,204720584246881338859006714030102189781,38944762012252443229196140943808222,1383058424394796122671637311369066266924768,170161792686515289028049539732460672742,2297891170954439507351533885161,2765985240126282349266649871514919418337002,20609265654098498594386786967000811,28051029438889180449871505870765808753765136658756285546272135576509585142,2765985240126282349267387741277867800401655,890309567208078544547871407733246508538740240399783704238105204498,1436808116996716155927594369992978168182640068677474072,20609027921241969256234967634843417,11230887676644313469867272234089114828805481027190937523994,319035490691580148381606974190956975901,119640661855513133598888466599236900661,17201266103293869729780190409168695,915002580665220243423894034934439027380830796692867135428943550320,353589089083546430226425327349546457012,904041075565377921906117698301859367216473538402981814,40891873363218994148061854039775160,297767842709465203822978041957615835065,1034939119228332507988415672170124692727690638884782342653379796062393021555018107584503715770,22123733202348796325780764285900096576139171771,506870043962541292842204882191072863802974643064986937863161780156,11419364603395549521834433775044714818783549374,921533980346104916145459810041292613070311894954281233420161292223,12971802582564978931135373705636804129161388367389802108867,17201266187924727652883608269264838,11419364603395549333665129952027683773618788296,421300192867131270303997275433830873013789851953691638092791191502,186112527843532957272772423213578983386,14605058252898962407063339382904796,1003475098084256860282902258203793255830600088354295333673936629936385248948570312728338203381816243623909,11419364616688397515918810575467679625897187306,4157804472561908646630797462653796390188561793070198198479819763976300167670700016,1383057092975953436239969910309873192998899,1034939119228332507988415685679717711132757184175869642547331379425103724942415455630343116788,36348306535164199564146639960578037,67345303231569170910107296125841027299037280953108590427516913638527096081843983684378943755100914998767253559295]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 309441499169019117468683256130433433551702938659122490008532328606016610109529019250955590267686173890211303780033415853928886885860819518725156337484521685132710235801954446811798616954840448577644502344809241653679460869415889948381217453118414227941173442625574503959730115308861851451061567542029293498090566119384627411085488313675389814969281584101201838140304031569361682867194986444711414145236599559126710670238313568662218676202690996150320124913110979518464148995415176905450085163863159123412709050398851338699373518008408994369318273346441304364581291512936627101459005278260608908442885526879985437305559006708930329628604332472898018430637501462714910396278444509877372048089225263254089825102547367787403119745135265522249756500827759008883201675633111197320163012850094891196279262250632126051308784520159558723718034203479848150503948064371035985853054663839911642930671322701359857333155821933824932455444636106762457062644505357736369209968654846496382196293484365235382758232193977320769573296422452552946382883173253898498930968797225499877637786161572468332182559485405243464237683958606845125617872418312096179598372624667583228711522545604936249910213827089789056639905132103009288219908188893068815613018172484406635577797937920833625689537256016920035478619053108550559440393889676295383240172594898248052517419465247182014217311841072002909847714437496710712279401138191802335991775053596409421219035326817307474344113775406847843319851193428769296468962780373314485309307880203939199449312807933486483092157973629445104441866208668303373174267247762387548921898865420374155027440859973648927121756214773703644295103871112499702434059311367109516852229157313425535344042048380421688505895549429686828176751981927774286690729281985045992433486287356180845921091848229091486791531199852042570620295778552803479629392344870660806581372948587729253088220961270865148620843472567476362942186267526230620835203233397482409311839985410889237262114923057488378704010334323978014679464332860182114608020203812805879592044706221701355435112661285009260561086595977950568144218176200534649901405950158170492081035281360022336487557889211433744896487051983840474517714594139881679089793917390603282407528775021638706482801893878797496996567276390732896575221559282556529183227427797865843745724998262047839094933175160777834828699149775189123224695053317570616888683362653423058724893741637385619080119189111203676591445373718464300363705357089511337150731209820219926307003939194768285025805300205794389644883808977868179627443797892939947992551519636156499772689512429212511544006103728942987456413682848442068859369859643052468485167684776647810215931143564324459473213654178462419180843228705315591808749761412346485858682117901331058469542246110880772829527059030930094409643132970829495068345644078375900157333237141569428515300332909688751995904626657989830405090488990994217907075319541333974086545271977685463008315555802970074594846204305818742263619290673160915504530982258302535412684906265802088420120167955819459606854865926988770868797395176813)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8478221264718500142592347305934964856311717916545659026063562574034504377218817885406086111008834,36348544258338844324355649970378835,37930559479656249563221,38944762041267400769710189517477974,2613537410111780598554251632504372954798167,3248480404210434936088977512537,2613538739745662274539581604724973181999195,22123722309989984618660947636018271381264668767,126335341702677308104054647481704674405235673691990032062180150886522290419026945141479520,289791500822561956476607513468725762145,329669071140211768447159828212205754466,418008983081371795680685155591557194925594909326067761230853183597,7258416750035660559376935191198628066203885621645651581050,15578673360389326224006584719939707,6228819237371858890066818179663399565635716939528687327363,6228819237372171209405909004707974273958080526494996011159,225985960004859883121437423467369732251,107677697782156332955455546982673157297491663838976164132886685,3479275619725654016804185228305548730739824798,20609394405902195605414496171595937,555406625929409567760572181243700776638626,117294695086869232311560892440361669062061644159145,28234342353514140914921465812195498,47371563053654512605355,1383066401060845061311529570453636579203244,51428246199600985144530917411356277988066764393906338824362157,108163253709872121097180705671958349816611776010415,1685199085051895914015898220603048354278323534860921597487499572254905,11330014615965239826388342536995014070739835067,1851276983629407732311369506701865573292220,22123733202348796325780761629568949961963739325,1034939119228332498941827416680150978199410566799650244394944590828580330189769780799094233279,374189365104777905589210038617256006048644514963364032,2613537410436299155838422800463288764602562,17841979199966738517244617991701190673005287619,92816594640555477961549135815860435347180467263685,1676259814372295597929842377841948439695405161499728070,1132574708316795968929658889488231364565192,92003431853065295973787048826941558039723717654936465089927369,6228582750326807577542137670481240178711896841338178607310,301056917436312402043869398,28272977331483134543945438640058018445525195432050873993659011462068279519,11330156173430609232314494967953964940029991150,87699287088873276147512573420050099049219423246649,170161792686515288880475587142784260416,127330170300710054212955812284273907585244148297790743123118468469213405144013205934283109,1897367392490954018146810991047442487762271199681474632827951240191391158824606059,127330170300710054434067860953255967009219044937312915613323527941406879011259875391478129,196730287111337313521205276451339868558,19489591143803091491659474852273891300110457741112568787655875462661964645720005908884,573444107586118454342611176347832508851599745002936894895252117102960410589927534438540760478651422710167,591068576128544786375825970004992613784727389860492011270116696265415225034068186163829709114495518074078304919460248,51629113407233371107394007869910236587709098125143264450877871,310731423910997518628428211,37930991895589221308854,229799776076907114195693400323945427423229651930330980429480553555894623902146,307103908294107530012400077,304686056654878271126116814,1383053771528834055321135202607704186427856,170161792686515288584823278805165939154,1524633828094221989609609226821979234015703,11463966105091048227180732946938391636655512031,170826000966754406730678622204990593504,700482399175885653210298252422379993181732085902186978,16020937708526053950499601222104413693766837925227683382494310261084937768225435598518690160679398,3424323004170492358904859609901388246336037499411493752094046755592684,138135650998557112947523223594279804034427738568903495753138884086585740170373518663077131690577212137833304759012742842509663170715847293194510839949193248809733539711452123709197954098239999]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2420450009970699686640791205518210135646190830115898478457605848579639562507296879836470077801323917673948306200622157174422094978801132875995602429121808639032391302690900633843986876233903164244473582820476483156209181740339331382772279890415371899141866901961552078627776094052250661301489955226815000854289277036978298005870972224354631481303822199818047044771809971357756298729417837525080049065298472528144620506911668748480929908707396901785019704937524456810658028817596042116150302324595112588563419414601672864015510935385730097530282043193601401996268253754528893418210360379405806386500264744947238326999227411349936310618756554355119254492027720808411238630719791672274722245469258437941358601271422114616813952850003533469962119834108797732811911425881510314145238661525247156239247924418344330237545665771088444840017766772487122045561822664283180063039206253658872832259893044730185644468054207324462006054393024007954737910951351335491514264722445477227039154521126264507297909776869130056416710528395952949319298621585013908835673539581705678009635325959098198088257277107580923606067650406113880774016701138778686921279894609451864062402119137933030712978727383918979123156973217056940973029124514769727337574075425918444680489879916107561867982862693486946923214113172526138699715981528046305359785575654030667137840800492725328957088229878284483639152939099234180937288159337612036697086693178517498057284613405288270395128621245144995573778641496473021312697721994766509895319708107619667337151331358963493806530080597543109105398657638398274899789245563141410390202433521469626158846267253725271916539216883727442122894777826632278914778573242570850977586979208879528331447272609765058463045423051748575415166413489489954406923055484437172877315907336327650199489131320961851965357200137603532761925442920860524539842526099502445162190156373726277078901476619486868061479970861466512290031394518142027422719267657388120976855908386131897242159739880065561216987312580359209357294730161994656234704576973245935280264703633538756575274048836956696850339824378544164208245190681053129689563380870910389021291221499017074052986642866651637761738756309697620651485990958792835065771768616848299392832000551328129158763482887450619383507752746676574066305725129189034185280247772564198180333377153831950665356890888059429244949407193857412456735852496384345315287933932452009787429994143587877656378428925613304511330048425533054897309156190456977729424416096630560820769617585608455221620071541800684124811435644220177760845952596060697374204582737568115368897722862386570187926578227817331067617959541853162684583403633105159942220071309652221859122358156494681932079134830810772952463569650922373983033150942484788009313466969578994824882387087702621546286303338204437622465804810204500574789993425013291296380102734872192683728446151781822100189295511291784476916878216832679470215016755632057060487273316878768344407034034842599620305230390474371614124530545017716469675746949177056249865766658692842578031751250545558994044261706520197)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [126335341702677311637991433017139093853916094663677445308795563810514865727245651596647176,39025871806137618413308248242199312,131243521708245433962492733211368794208435061402803679435891075971831080267496784490095844844812475237,40891873363218994148061853771275110,205712778838913311648423129355998101982504283548446366685403913067,11330079948851434335236261264991129612573907886,126335341702677311637991433017138946725357032371966195286989622050956609903314747877596082,8478221264718500142609537182018896334142716030375568805025159032364185051778289619645981853326335]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 918511800706420903855920257115464696255124556180780399090287977088898665201831691133344147120583698973548217729597949688383323829487791233590368664034344219190708484666228323319426595753144185344046839495848249796840816547077929264652136490727965605607475356728451425174103893397934832362699722766565628327291114294484371841726487142378666563843229173201661433822678614629742998605518700337434571820656542962783903123535221373430422831670724231473546087437360046851912826724175039396669392602977368077518284755784439002055752424558952334252164221826735666961795732143616372638830974125234054139235519414715723519297633713531483760845272538728709406798377753009153241573423822016562785342374725763654719991140334387911029778294959493678060063574606284624541741997639808149261184691327981625685327749089329146115751970333631570437047949129546324802865963101194973917422880853144469166153200363864816422883157882693892817389927921079271267520821082067512602710280929423529393427861504398776882579165097652854772113309684124153879056427478692994831981113144455407538428807628402908879699552312084125162307379017795552185574825902783422236759171483380236306049639840883969514325119993725773374795051785189565730963454036363692579769990638943719632240874700155756365975460124062037334421962883558455611116238993266112101779742018816238542405018822760079863904056782469670313709328860973169209911942474652385624328815476400734185137445811813384566893446817318888215066571395307889708778975957877316450489213302387568257843953216247619282016346442471855480036023246843583316102260486892051947061982697647385728669801865988012975938874853170521813337051694957368336524737367071864825835547802365617975018093407569846701833371708021916792898001949131554145985798718517005564653725483278941953244490456134466557177796261604344400573242279662106912777409734873231477504166186102878804685349004839441201244494378830315573281747249566647348423699558631487252098301188439236197000967910487224000182467123980899965361968121959057580767995390307326092945189837167398560787403389447751932046681823619853990055355249248352932350288175628852529575166008674305763286821962461211219869623641386031075979562740264441449233969293592405965060676232392823987429673272648439278621423136551353731753396704004614084648199641312214536673712957510541094944621550263955773389705192479348257192594570796869869411577864241836162469342334522805758018003649710662537335946069802533473412605964933666086035849306613545902271218999704906563468843528658249598314951750977406342318972927339550889426732037740660420954426077539155750661253874458975367077530061616102601949579950487458548977580483651841476361268409329975234023114613217047081860029573070266653392112848118493653302361476966054159652433346150150274323771229071056120182934719751037236378600016893040967953946545938571551090267915380980128390044322803670432458535304403143853490933)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [15421794641440101518309501100724969082685184615718529698118850345065613154661917891670,290170532924128617082428505,22123722312648440610230779381825885501825358938,1524633828094221989609609172778783705963612,337644682632602820524849223268886256736,25111423198109535113332885581654124277511383157483258131881061,5476950207681667727348360911976,45110396656728470197317215730113642,2416733410593332912086616513644,552514816676287322310941805,2700651025677343301479234992539514651941998,186768216868048416360783676347496111215,2700649695394573055267796841250012818447472,1922010519275993548615007686744275989666930,3248457433439234608620227501171,3288099322646693184499247094901,4991683760158262372412042157174,2177975979803427210865569445855443152149623,36348465030176330096057848561671288,319035490691580149267321009060750695545,10794834846150292915297037800674564365531323515,85508105368150104151647735891403807691071281011839,4549891071638355204385110300131858758770990208,12848960464113831284714535611809212740503681601742701698178,7441366580326738010618409996201788477101776130325249781166719811329157,581530805432814117352053894,2060145019929749903983484869767,4415972265571236923769334239126186433024466057,4549891071638355204385111628441567045143862410,4421878881678366561323925612962742702193758389076683844097415449943180,426761587546799704031468688,220665883629064880959728941110247464082,350926333013140101358080030046031256723,12533438077971378964404104006638171305441074325,41657212701543814136491609436916491578882201328792,51026217428439573146002499201679664425168951774922564505115802,1023782637246374174374468139226923248000974142375566494,221990000596272916234886397727982689439,3054543357965766047199626479617027633781926,4753999269073658457680864320680,227315350190570389196951915093632982191,180781498580257865092398186884493483184,44218069680258061298294207425977521,4753995642296361760984998616242,4753999269073784576058590207158,92816594765811295166535952711033166170015563455671,40891873363220765035519320851717306,26611551471291883068604057329114303,3288099321908715335158465961153,307102726693618923415805122,41216362206317806371462094016388291,22123722309989984866265883110900077783710833860,40242806535669791162333526314458309,3169243775968500065764688534728,3307908780684068553995091123406,3248459852176353591022632312017,204715715834702797046487874998929104085,307089591692884193088675035,92814275324939882773936449794468342029440641866977,4991683760158820860556136324323,4549891071639085450359005602841166739734109413,3050580465614672569824460446952,1017796326450663813898155357799849828476367701811502315,26936753373896624423361109497650413,12489800319747866627999095833003231439294307570,12489800325731502266849012291339169583126027508,27098388734991847698855394204130549,40891873363218994166107038606335222,1383064404947162006199666794840146907110647,40891804034950016707948960175267068,4536115777825301100790985170174,412537369867630944446187895933322910433873514185861956538360382855331113278721,40242836246230291163457577316523267,8337787506283837963453688691096369794878494285232850705668,289786876145964189709578563828674338056,27098388734991847698855394204228873,26611551472500956498200073198607627,26611521761939866039092088924282129,2700651024622568840187506703956555796487442,1383005125890874026729080467310815207747940216016903447,7171536714892235045580014709345341901808195542800452347035116464348445,2700651024622568861949056900735418999676190,26611551472499923282298785941789985,7563168473163107456599300376173045422169249273789219735754032166739234,319035490661869588767247785635882048803,184168653947468969907482902356989914389424039927077,3268310416200443119517873315111,26611551483380846044780974320131374,121319355060043456867103957465123348651404796468528,204715715834672573900997509266607873331,329668746621658106478640128922217880885,1359057690321777570435553136992232079455557307076812086,36997581385003233888797828038532408,121319355060043456867103957465123348651404796468537,310731423766811961808788794,168822178997538773736023403052206431549,19447632882838534075670616261987366379078688062,353595011656118440685056017081438379327,5278725039999900685954051054918,3248480405686282557185776164167,20608176126606247060095259744935240,20608176068576627000864955311594825,168825992140099338964572189810940452170,20608176079457697319223757910580555,904025729798185958063195223920243997257251875310542156,20608176089129546652041755866832205,14273859949587210197369409535323733765383003470,168822178829169257281802673811880156495,20608176089129399168174354756574544,20608176126607575315749356815261009,168822178829158375473578510065982807378,168822178442917456734300994176291151187,168822178522149246911521943193482632532,168822178324069168038586445271788690773,20608176067367701181245925137554774,48371213208849247675698572812002266418791950628971665615320620207471598936,20608176126605804284194292234755417,838176311981888970907776382196517500353720112434486618,168822178829178930164063079147588328795,7847215345545332843765644555391790419436486160643772390748,168822178353778520055615952842146422109,168822178829178930164207203133099122015,904025729798185958063194807965137242451791734156565856,877104953577432876103123881263573643337497718231805254529204723041,168822178829178928393211685665925537124,168822178819306840592978487195377868134,168822178829154748991339639946965425512,1383022527611693805350990160007609935764843,297767274722768139061941833841035877740,22123722309989984925722065911456534675933502829,221990000487332983556174780021484920174,20608176089130874907695852400352624,307095643360067401065307506,337644520323760029755662765191688756596,307100366303098983944166775,307102727774482833988263288,194748527886597060954438363504550474099199276326266,22123722309989984925717225633331502686959836540,168822178829178930164207203133099384190,168832483650209137956524886657809653119,1307705524235362103491457352333503247477071118604857828405319833853317,310731423910927149884644742,1400961865891750084465633453931906459156453945992715657,36348613582981044359694239849684362,40891843652659822492663888360480140,1595382863628683746732840535666752228087485845148376461,289791906470754029510015992413751483790,2482868981214209553226515908744719272123791,329668746621658108987397322946716900752,980516218044207988565208046993,310731423478581585657077138,307102136325647616044309907,2765983910492469977372519177191936145366420,2765983910086871308945686191925140410736021,1481077684479304745669488722154015387032982,186112527843532957273078740564329405847,168825992140099338964572189804229565849,307103908510236331661467034,4991683760158766782167377419675,307099775862982121600982428,760324675292698253543304999163544086577595452420627880,15421794641440101086920733335169027637357870323729251960715350450014928029666374688169,1069691426925276478632840240554,1481077686832242582297137764856648096292267,180795615781165130086607510028566928812,265866208472098048201201292958958624173,180795615781165130528824955840820845998,180795615781165130381827477201077149103,180795615781165130381827477201077935536,760324676095552307933843865378310737504762158498553265,40242806535669791468534312994348466,180795615781165130381827477201077706163,2177975979479423655979078262290652374506932,180795615781165133038158619416132885941,180795615781165130086607554010105552310,180795615781165130528878979239771381175,265866208145285504607391823870806203832,265866208145285501951060677256630771129,265866208145285504607427861463918190010,180795615781165125806224226411555855803,180795615781165130528878979240308383164,1481077684479304749297151660751038913453501,1481077684479304769848595464308952161066430,1481077684479304748087340397420874096975295,1481077684479304748087930711245628895600064,1481077684479304748087340397420866311560641,180795615781165130381305026650094968258,180795615781165133038194654805926059459,1481077684479304748087340397420871680826820,1481077684479304748087340397420871680269765,12132988410529731234207171807485343683348045254,1481077684479304748083651012548743569513927,3307908781126934531351048035784,1481077684479304709397581990963047888723401,1481077684479304745669488776206011840896458,3486156429862948599618776079819,329669314529125802308349581039601458636,4991680133380803528527202459085,140904982957844818854110675392664804814,1481077684479304769848891062580691320905167,26611551471291587848570910898626000,957909106482239596032237279428649062292743148188507601,1053711263092479914635691972862037320771171864291679698,41657524977319447509379147341180510025884494831059,1484780446829603364548063131017383164029153170867789268,3666970733818021175494846775293630853111798197378264109411394165775830,48371752450567317490006086854445164609067813990701678662766246961436958169,307100366086899813547777498,168831509936067657213160416713872711131,669741501215052879916647627000404743658972,13069882280004272184011145282525668649280854458539647802845,204632709733331668595484455248590324832108215868894,418004362619582039682807994919200539140098309342470826775886044639,921533980223490310388024151605154321805061816319459314676545363424,2177975977126178853743753803146270494694882,4991683760158784831758849023459,3288119874385482509203531800036,70912369782674520672795664063962204208562488434167249878752745,3495992240590191189818653908458,1524633828094222000485218966619607462485485,36997412994932236667391085199465966,168822178442911411219633093709824007663,204715715824816203021845010916611595762,307103908510306700405644787,1481077684479304748087930711245622452919798,310731423911032703000911351,319035328382785717596954472406549667320,11182284821114529262358108370695701348401233537849581116922,27586265977131234956930633320668667,8386827364322297236475642996546955248066702032110683790844,15421794641440101518296337064266417394377127270914229344006471586038171806311211179518,310731423766882330552966655]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1379704683023404082606150229135591411798650417859490519268611340733268037973250567184267497916214473136032213596653217867566697157543096003906690784620924503781707521242417286401675570432806615765220786246905550357771587304504550318752645515566406835685886944869541655282780861803492565766834153660229489892402664772082285497672755441043025856589214304403094335465860519545418440038624349815931979588395111715488143011194603185563198552342609097624498398991976549929606436058391969563161076542021922086664312126237329646262535793115399321995197216103411357347202787745407254088114760080888149584510668060953509247754231689712248242045837846461085743956860650993987905825223913089618589117231682573608549384526722913180412871126218502987172188154540751284918318523970234964915737627382602042807393066182789948093457536768822449821285854701740972284558152640717166445719522965327961754906301366724815915744438707295522262413883313497046041745158532720831395597496654002348785500874947483839266641655000918096181831760282628796106292729950578153744975385235098685353076182474727038458277943486940546052017112412679250133743950690763423710521084421201921067621485645416063166843882292962972713620353162886425489025979683346040832474438804672439542129456474361707111177018627098332934924817570689126484409465473169293094438898184657005175222873217377153151251869735681299415576980613697619872102659863739922483387247566173867537238546323422403869003095733923695225307378133677724504531726342638248785807871296135945780639274204706356461745363330999572418505384778690492918084199726103771457764155621857519699255755453680238832041639938715117335338183577348395701334229117410971956098330999484220001714297215191006439805951989603535599599587548082590144378878548849053889576314454531186290376376395605818644224321186965754976169580535116435561573002975992394964888394775046625771669131199961877128576716534009408905165159868146744748818070766608684554797426394827358558227800123327044454478569303458460448358285834586789696312728712844413343281479586695967942395265693545074781862281903185064393102615832717939036398569248355538199119454195975511538064568728585776699937038238552043378749930170034795887338870563827857256533853239176707398158082252057393397787919829482831930259193642520885321831798847374936947562813652066622909691420742854515392539842664612378316202537984774957004671752452851448490163058099825314734939347503012539914065270231898708533854304296752736149150681751208955398105062804068593975114565986248174694326926219708961920072172981322731278500112652105360629356631253592696656318464801780076685249353185784344387834679820735212151186167486653730760053348659672824805740401507133152748318351195745781353667575680066158148438079701209055009712170834054801281207766952744665845182931508882708768628530379393729397897968163337639101917644953282824965271198376869551418338987403509958205597821462615457339153458231401259919722915821980034702233645460444793249249368871698827060236615998801356327428724530766193810497183462149486472240270937718910948501827720473553657664242548651452756316130601061938775596571968216270689256710075063504760373016570217891115113940801434374156573415695852022748247049240461545617745365151152507612182191997048489515836625175814158724245361891755672989951396100794866328306554496727414810205786640632702066499552350856699156536039610276400085529915790980935072274518327434527105454371805424695529475042467241114002924844146257448799440943940606133979611432430358743978373102374283563751829033483416783473237142719603515876263144424137512661715607445252403706854542461398671703319542503234692856285935260270898121945658336379147897234718154201078532051612234128190693353302726584634896847942036144306492923315405443980405422464523037056640253668697426458458034363275017518198202185519071306880718310700893939194807696043446771335516413002307614328924858396279189411237718587898960978003414302063485793145242000074930252937729879350526606396296121059576750920335207648553461132249192378751284692538759339491739221983893338871214820751569373964157813812936)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [36997412994932236667391087615385089,20771703161649568810587267012697602,20771703161649864030550040403451396,170161792854836449777687389276884377093,170161792300233267696457025155491634694,20771703161648830886778927568592391,170161792300232058770637412725340184072,20609394425247961351347231468232203,170161792854836450515701271814878469644,168831509936067656475236610569962200591,1383073047606323604605112721357579065138705,2765983910492519486506887128226333421084181,24978190467495476760430668757238696766329658912,20608176118145094686557534516846116,43567457720965612307584063237168678,168822178829197066265543118548449271341,307095052920141854283800110,319035328145097603719424473507422936623,6228813244119153518723571763990166960690552828405149965875,1595444614258393909826642828961561275319319438706187831,20608176079459025755046030674501176,20608176126610970003109259564555834,20608176126610970003109259027684923,307100366302975838641856060,337644682632591943587376195696091602493,41054112835426906666435144388091454,20608176107266976171547088184942143,20608176126610969877001872391544384,168822341306323534147424886302809038401,168822179037181870983875890210017386050,337644520244546377302857073484476849731,353595255054926325077339456348680691268,351601413061248951267983745758260174405,2983764625484199120498679054606510600363590,356918325044291887705864444377319972423,351601413061152224214249216136198594120,348942957069582392468441602015637904969,354259869052722055960056830256759283274,343626045086442728976826373774516526667,346284501078012560722633987895077215820,1383022527611386786549840828782401555537486,6228813206115516428318190507457458707338423374938097655376,760307502113160066226074689418498050457677654216777297,13143442065967976020236445921466012287449149139066489806418,2765985240126242719469357084355943376756309,1053712000310917601258002351844624578029231796629282390,20608176079459025628921049973268055,22658951087114342696417313383865929538234883672,20608176126612298294796551163485785,168832158656251441906094482933015256666,6228439048541149770619054581268643792586766318427955109467,6228439048539856300174950613710634472775199605318345662044,168822178829197067003466924690212298333,20608176126610969985094860518202974,307104203621991767179370079,20608195960244571913355597045571168,168822178442924711617564414644201725537,2880318775797028364749323463509496731639395,20608176151999740110312221243645540,838176311981888970907776382207399308541855063729249893,20608176103640051210814790549347943,168822178829195857339759532720589151848,170161792300227221443631076374145277545,20609315139055531699690574008163946,107068475778495224133578667242960780544398715019149639415864943,20608176126610822411142259299360368,92810974297361477849917432359441111885541865004657,92810974313708989005184663060406084701482274365042,337644682632554458769553936689547058803,92810974313708989005184663061734394409768647237236,92810974226566793820768011846666573115059318398581,760307501042462914639459527770323053570053829772287606,2765983910492519501018719600404085436456568,417983469899142690917182318765521688584947288761849536179060448889,92815345907744629510405950851358845418462343241338,20608176106058788329797192954158715,168822178799486505175120039365488942717,168822178829195857192149551333893774974,5904689112408355411203125497904396500186905252539577963662314056195711,168822178829207946155125728250884791937,2896652339551280122075861096601759134064258,58751089024464884709607447333104743350457642838499708463748832951875509891,168822178829193439488084274660925251204,20608176126612298258763356098010757,168822178829195856896929518187463286406,168822178829197065232363246062506450567,13069882280005119743001106027832771724129721710467921059464,28050395789628903723804940300043905764024136375175848612507921353814417033,2744205839009609158382258333597701045624458,334986064332192618813333845438059388555,168831509817235082633918801613632708236,3054543355125941481254251634837141770346125,1595444614258263224117132166666286881188899536043613838,3298179350409077466809254387344,96623378595599631876955210676384084783382627897823305381977749,2373973968580450940227267135738843397496470,19447632886161604065132905944246884029779549850,168822178829178928835951557833463602847,285799435537612702230394084892914163360,1529960702877365596240735352364027015700134,20608176126612298114639359044132520,168822178829207947778547299729746927273,20609394425247961189200049207189162,168822179037181870983821844815465455277,417983469850057935182691926622460972989450019379888495639469858482,20609394405905148075365978385358515,168822178660827549368528462949940207285,20609156682730503170982401571430070,200732819238884918937041060379882659511,850776880660347464263886541157929466984176115366992406856815713977,60962101421236279556992663403099219376069564768280164340617498115649969854,110354703344505121833886088583311677182776329903810,191471522854907591063373395578378024188335582453443,20608988302330026630411814737288901,20608988302327370299265200561856198,20608988302330026666449407849275079,168825992318389304531473313592840036041,20608354416567091306466213428993738,20608354416571813961219042181521099,168823639380556304545369207983657197261,168823639380576855989172765896904810190,20608354416571371689749830440066767,20608988302327813021100954394009296,20609315114873620439880902889709265,20608522789722129190483489150344914,168823639380555094734105877818840719059,20608354416571813907195642693983956,51023814152119558121626780657577918536316065498972459515354837,168823639380555095324419702573639343830,168823639380555094734105877811055304407,20608354416571666909717002950287064,20608354416571666387266451968106201,20608354416574323276894607799197402,168823639380555094734105877816424570587,11329720558159832536891081115285694593410834140,1383022528828856267482584420665419450556126,168831509421044699971958292126598831839,168823639380555094734105877816424013536,1383022529072245211741067164635024094699233,168823639380555091044721005688313257698,1382991287021581874521524824874190039686883,51026070266955068987073867672379911399624577623473592547417828,168823639380516404975699419992632467173,20608354416571666909717002950844134,168823639380552676882484662956584640231,168831185417489813480774727335821188840,20608354416574323240859218006023913,20608354416571371689793811978690282,168823639380576856284771037636064648939,168823639380552676882430610960130776812,1364971656786358369491404813140109785871201989508472557,168823639380555095324419702567196663534,168828832172687578156315582953941376751,168823639380516404975537248620041707248,11329464623280799003302975170260316043903999729,186112527843532959044182318031059853048,20608176126610969949066064036110074,56449927384343608192787326832836773119066589843358324843716351,11329720558159832536891078458648250420499291905,51024525283940470614907556452429572892344039496892629968330509,168823639380538165640452470120684855057,1383003253805685599427599785564155706351378,6228684518705658158288436848347000794999010833151527001880,20608176106058788329797192955240218,1382991288968633785024853085586683438079772,168822341306362220511468274193548222237,168831509876670716647561324345560538911,444337255002009573680537873754607814501278412123529178248613306148,760317002409124044375278725694774521730382121121455924,20609394425247961297308433986297654,303084592433386069935096604523296595768,168823639380556299527746704954421026619,482193547336078618384757330581216888599026385126530755328477276881614861868860,20608176126610822375113462280068927,11329726021952888870247489269345047591824826178,20608651543948696165912786393636675,27586265977132563122503940408385348,11330134405994167371475478588906743922664316742,4991675295168767875983320194887,28558593474646200765710439046487881,5397725662351834653604645379916,1043088755103483468500437877823950727346448019424411077943553004159507971423622948679151263567,92814810575499730993445163947334439093975064026965,51023372790408806470837193371601008368430836106517907599630168,20608176151997969439115500965109593,15577653234929713199536579652263774,1393965406418228806918339477766406732685151,170161792775660278305384639370752434016,170161792775662696747319678987807498081,168831510064865411602769660455826235234,170161792775662696747752024552035065699,168831510064860567191492982087199629156,1393965406418208999876677894055665813954406,170161792775662687449025648777174065000,1393965406418169377329250675727937707581289,1393965407067295621169210801809392534036330,1287150349333966350923358705498887447890991694124326763,1383073047606749469278286647425976703131500,1393965406418169355568585922664612562870126,11419364609378130386273828076042789333239242607,11419364614695285817742603718825974729155190640,168832159131683288365928584448145104753,168832159131685707841007392982501433202,1393965406418208999880219668917818047864691,1383073047606749506759709421962350764236660,53009887715798469760836109319637016849117256227578459843762454393581510517,1383067730289078530715240036948855913717622,170161792775655433894107961002125827959,168832159131640971239371076444197625720,168831510005409222455956671500292333433,11770332094436563569597013094417703052094450883080255610746,170161792775651811249224234569007898491,11419364609377643360848079319953484549623029628,11419364609377643539118698531965931910145154941,1383073047606749477742833456155006065975166,1393965406418169377329103101775348031168383,1383073047606709862450584432903169778261889,1383073047606462257515109551096767332097922,1393965406418199087894768317426600456494979,1383067727935932740709630047971278844206980,1383073047606769283569961373962340437204869,168832159131640968287387621495626276743,1383073047606769313793106864328073027264392,168831510005430982825057426491041128329,1383067729964490645157221452283047258365834,1383067729964490653619849763538041157721995,168831510005410434038107432746864877452,1383073047606709863657001495323777676353421,1393965407067295621169358375761982210449294,168832159131682076930883394836155080591,11419364614695285748426424295234290076645498768,1393965406418100030926238367416631757905809,1383073047606640537805728120461164474277778,1393965406418208969649695480922604859563923,20608651522178586121360400470974358,1311161359510624735540790622619434290358677816387182491,3423970297216707952987405153657074417368221789196973727902583696896240452488306595,20608829785553541257845260398927780,1254940492635070691922726200156018719835068452195918411691962915308535917096240227287895744429,30923247796990458387311106996710299108876464237023511716033597539310739379,6309029070233814146914589946707994590347842322958186904131302649896884,170161792775660278304808068663527022517,86379222260934293394125185315498403802626011924128588990160822,168823639380555095324725947350716817339,5904689112408355429162423438965120412450189285763142613169307801362366,168831509936086993531975224613552529344,3424120585413776923993557555572159635526955453063480105154765534633922,1383073047606709862447632449448221206912963,36672904358092898409111822608211908,1393965406418209003504488424676847299076037,92816104192975728103213977423244195063981560733642,30598917594036289467758443257728370864775681397779303244391195817732983290509177298927,11330134405993599285735957130122426039106183152,36997413005813306931700097079222257,168823639380556299970540613720418295796,168831347785746478041914672827089690613,11419364614695285817771622071071801498553196535,20609394367218046000085551873400825,3774810522093561778935063586477324073051580400879345843668390212902910,1393965406418208999880220173389146034282495]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 24536536527765193049714311468717727016921119375843835071322410469217108091192082400988057519126927294892047806093049357782570704768796307592258557994850142211971615777023466719432021301637824179951150261602962110395297940763681460066841287017086113085920165828106362870740818790781912408620963732213171729196816589672964836982459394882916351351406519930518559222914567770051027079492585892059992750979849290847143877739335892929899630695652372178219846423730610491899067253360206360610877491426793927499659963093162649728951983495225448428279457274701476518749144148872393799967626862959948789997013789469500967874347529405119021728962326576810904035656975066862357685989196932922234159687871759277300841067741299760449374461452795146573485673363735777716167407504652669116440460483734752912009838076665479927055587691270910444417349207589856781701954000894343886031325616850011043259833075617447579457302001185814350448671080879831152872353927930100991093446378517067894850738160455575619132687851736041691535323176813855318849579802006571301471494336583864947182926803858064213076250445217329582697239369504133886624324839242614228368445771725639818813433030886890730682638235284730490586969503946662623851504422680878559420302350575921628367066202205581677393724365625215688639225987867918862491344236734037920008329755660398990362580702338062821591980918261590335470564830021744657528793761240644464396224086919970607170811300622091115670465166282798201438975857263514075910618566265274023175925854591718164570682470261376044564832011842125663260561221873251765940440291885365805440281595847150462350666900850334443148160307512924653885293825870538207042209184334899456565233626559396187302868042624198952967523883040526473973087604271770218061021029971490385428457217926769937250006106079110204269037803505652937187391529051892839040225494398690845638404869305677436366036532488016113649547820947904404495609769265351443229311376000029962486320684649173516941679488611418455996044152465755007732150000191828101387323267862694481767367965614229067066518267617813537040940937486524682791735877137788643533137289360610388245403769178205872638241155471058441791022058632734317622626307397757162820436222579293646549674433794448336029210164714870964146999788792580206231115748629649036288378570232639007208273358688471606379029004513638147188566654317629901600879823602858266043562742779299369864275311828603861551541211854386237445670818171905993445054718474804925283354531572795971581802378108821874001603016730998288700268525268849765014365127672541579002020256747893963868878256056517268507152161658942805678410421542558989676569435692174100890100976878070708106180071245933371363568760576993480210176307426834188822665013148210544628205888501915162726702470906812782642217524315348615684779565397465496805863987512054439998766114264207432189484352145539598815807383820270819188701956442405967069540069664308468373204571768383706278149054465223716939609720787948861358696771067520825054430322165744452635475310494048263383024827055542366279508020760533900260887912312448304517086783863185850959410771647452267681470669264277863634752519199940705309212186661997870849356952321308178218812743275604685345700798872000618309254972987946239645149792927644991595067194864105827126073940698693745625270337488247789845428328886487721647863076182241342136530357934992179723029148790037961144963989544458616151906962479238652235106424701882689998864882377792231295214226763814954673806166376475820852236252435308264660698970342019227073517249145805706056494094660293743218793667403031324140103484537106088114055165501835958949914286352613404486885479616766708856949679419521164074313671944684293123423323891195772031380608672659675666976841931834915836049995305285800637094967898237275892676535811820374296825678915221837725009663450579831439232153772960698076026698896956882901032304112977244483245911907454286982915131159991510094793126207289899303511393112889554001324225374093995713039755123951842017817002191015005203843599085906242194663387578852200044433119031757133754692554915468173116958)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1383067730289078552475905114271354229104641,1383073047606749476529185233967137575936002,1393965407067295629630806041291490518900739,999806698961089448750610474486129859645218282430275590,766340586537137404908493939552859640930240510821834763,1364971656786358369491404813146155005265085494087655436,760347697601216817178233418765336859899876278008029198,415251246918693908561385042598267489833929374328280543484822867787487409217558,10544329670682864104658756732065972877857678193678303535129,1383067727935932740709630390249251793281051,11083768099240824646530651057340140668609124024668238782492,15577732467927930598208705726160929,168822178829207946155125728255180316706,8656295153737570329529639668898385261459653666663871651882,168823639380576855398876926950896967724,334986226641028148648544469576504188982,37078760484187058052609312118743253,51026070278929518838568622659318386497773141843033869747888384,1383073047606709821340022169600345378333001,1383073047606699921450913410660855216349515,1882534243830288884609925550481151473997622860373934223995213565483068525526917455,126335341702689976618364991594645827849221343363867018776637392595813434337257228712649167,20608354416571371689749830439477713,20608651564503092277189233121599954,760324676095552307933519574645519109426125132206973398,168825018762728329104223447687038804439,8656295139486635824299925494470059635448371591348335256027,4660951431708335000423698623679451339454023470963801114544118614451869748545519521573937864536450799805506047]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 864766105139737501599197423175966068039127818279142821707234976107768023049057366556838983320044355896900736868199307647471785083340840208626317305386958900613028018351321583165436798624316445855627445374418532858081523420672662445653059050005992754820390033177080464378723669241447368704577684706160824100126878628275229512711168917257021356233565589049838547762143653863342366992229632034211761030823655775473111147452437953027902240800203036673834005574773476375233596283986976042761889821749464613844323100472693343637395957664415437459278628658083773436255382894601828193980622596156296100270202859730743067341823074467789440014754011862474471540717237772958672597162781238103733814450654741475788865862027643293170277385793336773580162464791163717104105181782702462117577183676379673878279512585823167317391173105798333292343460668255958805959965309267590151887719492011070926881852541696843623541145582841604060776072871352329756432709467773789768734645552534161457023239902364219886774227952327283260252908727639727766252980711223649927672886104968738588145866414385972170655371512704427232534838885510675713009618479274348737825982656060302668194304978643816642585679655544820892420856662514861658260384041352420002925818683072911256613373126012046682105595204875106246988464675998761947719961791482938120327699951558129205155710716401843615562861453692107368957324426639217112037982534384878874944176200547341839346616367704646379212006115787399211631977152848745900789691777348115701986458750860794910668124817332074355187222629716960892660260449184317203538080963319486863910594010434418226971144696703748928387615016352344449239064589381547118538888234222638021135335185473775944222790117867221410219847980488752794202553442727152139229229410341853974846215618911922519954300258651247542659686417901399959120908290852351235169830724463200120131584844400562593515538830438321185678376592602287098535859350071816118580386078869923998758063772544372608667215503323305810408533744342861050941763792666373345320480783699493047536293747846712221723451469091021509018088535216865837811975596082057321032577119248249925414209630299805869558133318914821594616907026708350512024017852312400193018147380776404695646600350647335725993640001391909688495473547952138568085146142430711263860479322293525018221010932884953937658097112121202860931177791211800776567333677859399926141505976430154862674060582106185221070037239159333508972034434854362858887125169584597287467768093655681081647999852488613969519275787528158030136890731240128406214127713868166592327248656607609183081082959623434903089923998938356497159166598072877665746941031594551276325996904702565352464631069537471538068266803731474947267300261200295243670736923380494168712569342628005802507233553232606074652895252263276101169441526537429651800984776077192225943805440932903256751162598549355638554700)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [168823639380556299970306422137990259294,15421794641441647536421507763018289527260173511646037249676157824913062428801151115964,27098388731363889594259614822671038,1383067729964490613724854147716378148479679,1383067730289078552474724162259308775744192,1580431701878755946094407624953704173203978832291635905,30923247796990458093039034787730562305445120201778555804278058311756128980,15421794641441647536437964817705424614328110002979050616125870033049802651184677364461,220672456268730870334405212414583120624,921533980346077981035793031647285646203027074262365188960636379890,11419364614695285748426429017600772946290713351,168830859918383667021317929139690054408,28050395835709660561355223495157988647127202129502338600243755993566126859,93547434923573143132652890298731714862598071296802,8478221264719350075060415864660120990920148453175232127593351041001345682304129959815830430655413,581529036347038422503891896,1439800541376040285152459057727216271368031560927945659,15421794641441647536488975458982382001634914047638328481780334844884443626948484244412,51026389088892237553718094099251542257059588844135606214206410,750401104331372479100455740599687220724265048985561806316530738127,15421794641441647536421507763018289527260173511646037249349341654541722036227782321104,8478221264719350075045036344384757544523290640080015393372330707420991857083160438636678821815283,34691712230717144769488697487868737062346482271568599962950720764845986560200125478192222597013180776515187230375536133820185325524034361631447690612276995306779066246222685183]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 459148871180771739976909323280890698391954495095646845476161665118412669288571709624390006311061318901445150527353958571185128179273666418467705688772100010131013880949905483751709665094801458574704358489953758972023095249031651218345933545184575636957595455265514756030395991188025238847630928805133783301543911212514628311450639665895591589281242507658195058690188038075409173353833059769164059361329542308030054346850807005223448413173123887496377541857218219884931566581822094920404362221189029397620396050469530381069780571048578711600004615755948971915902951339861423195537066259914525789722668474803041567972769873286405905831006504213825798502888296210359406154646057311397096039813276307483244810393375454756096171773871925493228449517175794797269080076483102850769886473995124057644536370586849260385421292952997677350639560641270136005872724700152655234062712603578683003577047855757632595675347319600539347280173327587836759725752464793033437805851915143005390209717441780070245757178684733812198690849033397819267769420935405847776546025695464786402231194086919255538970072722945585433937299558009176354533756581556824889793371593222075809602935454642421987619497128673810753862419330641504857010536888116414742112175810729548673812006891163308328478990881495908973320189277054372878043543632206964428897313732622017781472163396708507605424437994211984654307542264535826782479206467917329946304513103190768038824005453667072867316379352493779213159933932338774415662323640337276111546102157827944002363967741008388692128632513001145792777626207775929685679400728218141991601336268339002484265124208832327457238245274610844257810323222255485551106307314957269829577069225379837320367932009192688929017098283082990178480195515607524646028423228808641562068477580913532830091726854794444349402284251664504714919655655238984762027554738996538778766496174155123736039994537145181366501389523040190596465987102068760614231353232223137252293347584657073977751015724020881836627159487274562152616273415083338107247109606471971486220199633150120285157372426597765294404664666182469409763254892373890711922600917048182295268260560494220327500271543686938523304213762565965714261734253729273815683905389561312599808372549561495603958037228726542189978504171667306733958512164592195103956274188922024105821321555732039827233780933883944439133244613600612782164085081861084997185495244800627009771383601462709918787182358718907622756217816107232032521512623600445077536366696637870213286524191769485627894003719970729760143063973093696849098698593257911909985682256322729514973097551623965884417657030104821813356072488728561479929986671496005963255995705695994609507224281929970875306875951344612023479977729146240021401920391463490287853220507303089199460811926746469159536884052656349108435235626538879966644286074752659634446574504230849018260744711603819401317088)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [15421794641441647536421507763018289527260173511646037249478087418627401584817291240807,1383073047606749437843263353948881165952360,15421794641441647536421507763018289527260173511646037249428569817055986373821326271852,496993804557203816579195828567785806420747232291074867433002247540,6228777328447256133439910656080751703678442857962234324357,455984360208198876787677767268234020312264975929867161354888714140345461777811,30600592415339030107297024159501131174637414925731691820652240371331472509147198956966,175391526614114343783787344258229048417383600235948,140364833469718278884353219847812471169785220708685726660651611435142144336095770453791154162502693771322144893707254835029498864589487692839469024960254436365233545106119293042876154330064383]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 319920462716836454353621151119197583808606931653681804989971952390720034557209219192644049863375707802663254858469725323740977055169518286668139898651015970340500808276895124978812610890512656630698569958430568548800286973260580954868906881050457263281574342472245399875555739928870922023511020756875995528479112727034288268802409561275641922895594419944320699137078659713705818131848578782730262635094415560573399186289944325573344120333861423093843088567393199054847605399911364720340520853806404813190343813227650173701183653051418415171594885628489423655776872814189836915741822184496558793628184627613746954785463695608621964003483923131730989080431391362927876348353823105592306876255960733739341712788614837685172931536559765217629955650643918886942524656756415180476757268857809488147811866189175973514571279334122694831357067731781013734028509484235852157699941320519439524989491821846057022235956492744624313078051540634088886952362908976049212894598739866030182589741708417051548322262477214812710384459527026892291155047733512451316112656611506848743870365332762714491570243312479799784898486944959537633994344251257891841539530432582103720298671236849929109518643653429960712399738657812919111829847984647561705513850914963172760755370246149180120144964309778821712136521135179531986498244149528586538955897196765827554250625150636607497895938884411994042146340800274299262195813062052569020311673964984272879700855812698282577646385308483970600372002167555326554994087233821432059235282950826185192141145031517883005865581808202335616598630661154448914349903392224572794136481642009178055580966871353386955337569150260832309234948474115836347105923048429989840597092501661394992879735143008482539457852515518575370364543963240239223370274257897617048420784006467644659227780135944344149426450689435138339885841220078236682901736893667849259692791701705696609855370566828790106700116462476048302480556794987438517365408142333548755571153823549570894560353353799406081941614286807669491267782546646742037795466814551904346643558953981960029400377011374364437010384762886384520441913482798313099628147087390848281916965558487705791484268591345249824121901738240709736209616778549711081860875652995709092840842483740715998798734224803579673975109213188617153249765497205476365663473453603237856480237008945943990839440510741231357926803385213828470841837462305104226080435442352568462157590436617998735349462968606990121941312265731145733864685533413610983261602137403338167125965575730322775956191083952367888900322215101105332105410472140038585110141554502129691681415314190891373753124301499524668842976970035943298178609545831308653355164702302381311618553551487379023824903442694661758301415997963390904380978420914379028298222974144200)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1882543291191607365285828584352818545808126649370854156400206414514042992639190706,168823639380555095324725953948860524213,168822179037181870983875890210016896694,20608354416571666909712603830003385,229802647850514962555535753639912521422982662596784012646135723657532278941370,168831509936084580255975376109163783868,20609315177744994003200797865682623,168832159131677236357628368708485785280,168822178442907784442174249822299891393,1383022529072245182725961725909210256090819,204721720061820352868215544289230988997,204721720061820352868215544292989609670,1677080330746432330700111087651917596108488,1677080330746432330696421738837172732208841,4516285765982921018704706905802,4753999269073766559479314785997,4516285767311194678402851448527,285799435537611493009426565084386633425,54240387573487496787175033417310524231113087417403203377014482,166622516697553511900806251604017289822409763333843,760337465662311783577049344103844288065475130398910164,112491940960214597294408329058506548608767805791162039990232789,552516585762063017159108311,5318293178828810115930768189144,3774810522093561814857312865809362684107822541788213474842745342371546,3424311485839630092317119125029138989159401147523674922321691375773403,126330605535629520573875037324968274988127345161300893497929487515173272736318964638000895,20609146777992850488116908047247137,126335341702677311527320835490828722834267654692313993745700065082702677833456792687978275,168822178442925920543257926281028478757,153190978082585192165234604939015241125831124975706304320300537334370264627211950553671475,126335341702677306999640410870319470002110006123685374951113870784837753266530943512979252,168830859918366738665210007631807686453,1383067729396424629246045631672765748913980,126335341702677306999640410870319470002110006123685374951113870794509159823447976910628804,1075147476746752182086835574635253886843722405958973149366919489206860110277410089603595157953313507485695]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 50457940825723839394452820338647892666236570624307175892384617146708853063092847281030496514018115129691465826204180045868554918996752434785867481851499218653808779930404602912735825549696155012884986904406712484292034162807626041071785662583856319499150565194276552211710652454733876931033043858532430129585864540209269529633912426978810953733301898104660878635514124339741859553146193026019496503635595591397392058439651320519218820037293905764587218252489595627260250190959573104538093103205717674023719078055675210541550384096860722646433693831358365985273882546702500090488554233184387831285860313323582853201114496943764269147727902655555698882147570190805572781839066010200373411224972097662598793314609308184488286839501052823344992394837835851434560091367225642777386318073650617798358259147409262109489997511771918604978898453063966086652575188644466745987590085698901952628152201711268892454608708542335425520279270186347964138867939314907298509690844587194475488338023381914973376715618349192293562366155138658299158989886555856101450550434375931258641220994406767227701869972691668741213156476742553017760823041347808195785925230623856900141885647863476759392949134156153159877798959923096700631305632667793846965811486161584170472357388877810836730602025146909958795065513253313089161950670036257501535725139192168993005433129337147511666692614193363515578099698110743317118091826791804118652889040180274786504396889755971495766259376481785294657158006413444108671225573366996959605102620876657531413820612355784125867325009293494307035672793928226426411219399252774476066540766630769850440618287822248477126069234987886356004498222120615698874549303112836490427922648515994311719651722544315615787928013435961718878110387460989312145052817284870245429044315501764195290881439450235276681299175287544538520734132302781523259620804056994266723910142487028938900160034838767007347201838100241996583442376684659420747150898781457592454676166452639850034997382818768352243050700335391904358922643266406902538056456306907686531274432332934057784764025522615702012581321403286310414607112692346455194566159668740077029408316191179325274457523553277592054916841005488739289688048386268288244839522292836280124199625354419499024501087308211292421187963191907649480165680200512066468233543297285067693487769989681541475085259682088342750278182250667540589138055862808807489573800104479175744490681212102797679032294161333476027839725843136760271761386045789586123893345109903534369282618784565647008503277451701927467664897031456729260124141059533500991832282557299560480823224837095331079133300825044433435283362969931047363671139209562914565053579386179860366624422067812979864989769355975423150498176846245414831209395247539294954901064955543754334487323434416144962327183904227196681967429078982235586305918872256341153292986026332409398832752802980976094006445508993646143766262821530157548806630407095047717845909423400711572743726254236607447917)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [15421794641440100952104542342568294677991944106895187371962142426985787615456696313990,20764156295468935706469754232042743848959341224523500005487944920671526610106983753866,307103908438293086831126667,126335341702689976618931166933317248677290549385807593085631919272903636377307668587588016,307103908438293086831126961,168830129751683872675860279554934319539,126335341702689976618486327813309263120678543636871769179516906389931716931369459018475961,126335341702689976618364991594645827807315341496667216280192330309762666905934568087464389,21156353383971958414810740171217924005949831566995904413518923691650812258216730073106906153501156978929645295323702754388479]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 699392350698376963849275846091982696298203667676346036166836893318633221490992609717240889107815585340139022310267531989712357103449230515684767262344744956036453188594624990407972762337439437245941124503651378848613306625646608910956410153980703886939773537335632646199556665403952561994761385747721902510508507175286898229321667214290639845070131276700998190344315109021170731249853035977258191598746517705873922831619841984450605786516766921240946795218515870236361114048840628909808442913653411574318363539529705911771547508936461691836195296497405194125507310313766921683263432879321267288791960206922818271500205403934066417737737479053078928061659347559535185863176498989199739968238822106393032954866223834406009356178312629933215881837352448236344467189660941878384479781233907097235206153816156665340849854795131107265276480779889511667880010432072876989257010883916218127165662702424658543550428885574522298364685694642421587866513690593898444330400993113642771874768239723076869501070081914572665118910134558918664230405254239794691090742406585887268804935818449839614159391207167446925417250589157005239610311455201585453707275232172127873990808395959821179420771463036702122920747932057223533527067494382952546190765840569713117630301845891517075661651455420075482182356492267635085682111356102148934012747957926043521087505462960230798297526439603248516246541304345273549109219072483018033125010485210864711957895812928186172240559548277140680822427596688591046685386801204668711710838957072093308591391735667337335865136067126725943805016297510834972397738682667962839035695891577188509548838038973124955869646761181015921620978420709617116669827508326950839154424786551111448913178218161205358832129004031454387054579441437695640447555384594660544946411279429643456455318283273540747120462130008172899489395239286628796079588534541062032807951765883475681291745916787266710630814472348464851258540081354571024947060579845937094395553379617876958337323541457126004192237872999625119116038057032442239917794428804349092700717911563675512526362481853563723312786480204783998901347236914918344723337468593931677587724000495370750137845864235601172192708035954055098665746510357980052944411895160459862681097195621836931033933653686618776760786371754477253386529373176500074626351064487610058585939504428825884835043688977618035011425331783792359764067882517469494183787801883751811344998948260207676996159243877843030019139747721793100802579116606975796220005978554129297327667000022616778616765711418287338844128277260360284942104877112788704136173843992096432999995369490093483585803791495553355596121200653632265105092835840323888164397936752221081812764053331055558984320461594857252993341780619616212581180738606639519578865449789294190)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [15421794641441647536421507763018289527260173522542384799828142346702939300834096294437,1882543291191418573254948893818163375497084868340405229248542852101609562933668390,307088558873510811219012135,307088558873506413172501032,307098003408192809157798442,307102432014022134613879339,307102727558389216709978668,3054543353178562730402330879462850680859182,1370957967805201417163056801065114061329167415106742832,307098594983131015152937522,307098003750571933954222643,307102727269976308206283316,168832159131631296880488400091336682037,15421794641440101518279880009579264347280008370925057527421297487700581948671851080246,2744205839009609158382258009213183010810424,168832159131607114232025461394845739580,1383067726799939537117495699568878009395776,418008179072812449249281292936347877884576650879764082768803277395,69453588600580915814983855087829969995700346380712093183212136128893585605852074881413268562264566365,27098388734992437994665753715092062,11329932913630597309738244644521422455767673441,1607417235671452225333989286804327090411918511132748392,1604455506439205557939919180973243920971926099988687465,8478221264718499905441101186417661482825241713744136951016474661433774760634095868224997509147252,625577196612855726779142494575013651926650328569058536117700628047204056058006894399810328888225616967238030226401911,168830860096694179899555597376829041272,4697654129345482414641315780716584428609093462234969156296339576091153893399695971533108684541355433522211453,20609394367218045963953400222001790,170161792300233267548738952976203197056,184783056765838300692244551509888674433,1600855086957507625270487396411640268302978,6228813226941959361773954071451731696576205106125253749379,6228813226941959361763314973900479752317021914103793429125,91717390485000317086149685378193062459436011989638,1882543291191418573254948893818163375497084868340405229243707148823151046234843975,3317986391037643551207640378184,8478221264719350141781084159177745939869195322829737067376782213414406758592101803154027239811921,1882543291191418573254948893818163375497073971992854869315481904492758559604452238,28052080927816224917654430613091831837833133796288867622391947972967508879,40891873363220765341768498928135100,8478221264719350075045036123286229986488543451623066254765695167980408579304477171572816719490044,3424326298392453169005938407855860064146192718741926003046657887939583]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 190614477353593007598339847880124017210523422381957197053136828171105321799189268376964665621749525364873925230451518979172848367291153021398471763317202659120705121293247537557803870298819385693567199537297557009991834062889194697166704746130559931684918641446574851957198212797066497250414603135758631329364979318316603738801382948252723610751894780633021043550199210556055853143613498497745408757186535334980115272013076873216027087836813351570339949410188985198270101734933944463619392649298484709984535204620424802849952662665899787146334570532802393697342035989779100470075111818152739997069012406337201802702360500942384324778809269990630129957450717913059834135077513919592732088796083000929997323294877462642662758429360464663775198061168402228857133706947471830268145823460565354811193555136773857804284494064450954284666517087173749535371436813464224329201423756288934585880702666111518833946550614266763418227567805055214293369545759479702640461004344255060553927457520775400638733746529693020455879826246731100346548838829753054917637415272920900990995883746014543700693938615979362341035074541355084282410867051809054936658248761567368281049286774044478975423220821882802148712509757336664011589576797179387939110133059073734474540626965267605791871550517075049396640648803280762445587527993320610742709711784322160392694441439417332722953790058917079210665082228799590816176200613538963261864768986630789707618825518442930927073351919424991725571663919308927348628677581091249315788313120459663287284847265242446654153100834469861984228169553768856202700980347952202540861133615871838012917791429674833855651395859416423206339818978160437999653939114558735732052254216269953902811528588854264311642562086158724468357687894046537417211958517263810594937071339554955511268216095398915382126914443307632140104748667747190386289314166784158577834590943193777975120678578363194429856431170420423421188877934182702785346740182564740368081044340842637353714717613900630680252308081729323369168994979774462826162651315697508111902562489744761981542685659639058194755825136693978779097603888969083794983616440527997814908113928645217766946524727370619023608142644567851374537431197627952290561407050019258250063177269066611880317116081698083648891803933366370192433321579415301332467266656000744788597071273569558256111047444536379947290348910395232747619815153793025717252145030812122406183239501758247140913423888281522491530167376870093643663677750479520000954315431941896318112044030979286043781060600523779191776248764130994676337245910934983437060643454502602937307084579685680102873360092408786237445232805029334595549676369681370779197161844190042787677229043859131942995336188129502398092021015646151007612450099213498604247544313206842487102550005242741665008198642047326574770553334199182565970968250715202939285009042378912035593350870821108060456169501946387562112125596195306977259649443982708596180945224740887796553837489984326863214169555260083617111024044608981948465670766396414548714108703675650253778071612754322706884074627981009788090247986130866459380044)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [229802647850514962555535753639912521422982662596784038033577935564744947772789,15421794641440101504799906676151073009008792538665263996544476372205382336619542064539,1383073043630773197473025176652914960117210,126335341702677311527320835489824312933961734778185664027121317233343213693911617329278436,15421794641440100952104541338158394372072029978565468793184545029287932950234051751411,8478213112596555303830605382895792630490543319424823712888786077942330325696608557835114626166271]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 293133233653003275960790997430400767195152603434629243715340267290715067337095019867906762799294898571723195290676930661203315442007229424030852650024018881288802632023513364754388902699120025029227626665555689808054266508861000501358916056203349523160152943274977317831385660897995664617798272982399458799318491024121938282362121241849609138041097748834150440369390042074604576999689427694351531420781519946164390677768295113079339218518763708451279513061034242848620194922390610205254759951853063495780407626030224331938754986071248914928169635704091581227590684328418375523588834890810003931276168224144510614016209390542804068900121977809769197603157706479070518791925556540022512297318890717142444439334212571214728834631099317346431212565184909485793357403516667774538444143689843360733501384656238473614855809858395094666698507828720029128454794826854772452528202723492352153396328245161860399075553817605972206291410015631751383322095101897024890148395830955787170391870139376706221870940643314982441810703795847601873892022121147420738374930893418597122140123487820797671565711090625322713074370390303248076558242522584814735970630757610507029774470687727452219017746264072772712181194279896987903249099161961577960280264396432822032317975353621828568058518679360665477967278141569012665667558222794243661516362750035138598605380970912623281378476627567906299006029183644361945066555743549035041019825953983277299453627899043571303448595187670928758486408987841832466860723349696866582001707948789528592190652988232519539630343318963791224922594631102579268683579738061748374141614648116121593707058951603555662562012870282220045783109689408650048032664307979523468281400398565160694857802055408237849723212730239775723685200192526761969581014823463256712632220278227609204437184847752050792598188201435984989966466766986333472943534039565028412130875734453308040121273369538343491280799730047998311198754574912148912335316977651068108411077144896754289602008392090649997009895221921766241083236048055013846811816597490088858501100273884506747376005824643227053949328562220366921937073171507868402802340699783171763616819215633242263801078101128298336368599732474424882338541885433819294401415117726276195209951483176745766132242396108486577734559731033466252992001070202573728610722067857735184314163897465745121175630073679035915188988971575113306896113959715639958078248700374298709120105983553195463889774254745961225981358872813533103250129554321180558591086504310063644755951997850737470304451763934303990582227083419104699291959434488193269113813542240678561285660490975051796322501394001293881945514891838524062128773207716896103793503971893500683803078805939831118097760836819649167740354978591789000394653965787367157423943511968383498834205159170481376307065154594929107957567742041043636981717293013168527464626852)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [28052081036439814765080048051747133962766438305271484885627983193773813371]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 124 s15 11776 (Replay.Compact.unpack 124 11776 34435498058026048949653217413819775919172216827304148806271715453502041954401702595764914483634560273758011785972414551679758206752146169338393449042098814093980224379112901223658602816548569005245185890541340516472939825786085599189918787701671240951659724584685925723466101942889161294171231706906764781811605355343481445158091441334123732331030980465581501657489428006154315896617999000587797663957677798809542817439983193198229197745588594874487676568335446518098367698139363045295870652515332771594715068339229585890209980510269193940072869042522030110173277231548292786910564340079416343789738960422692660099282525905791970105263730846595183553685585994131747600464794410004371510441191505878023059176261)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151010841286076843378148409690105371856132025036788637730721825451933704 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 11899
  rw [show get s16 11899 = 33471151010841286076843378148409690105371856132025036788637730721825451933704 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151010841286076843378148409690105371856132025036788637730721825451933704)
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
    (b76 : f 76 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151010841286076843378148409690105371856132025036788637730721825451933704 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151010841286076843378148409690105371856132025036788637730721825451933704 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b49,b56,b61,b63,b65,b76,b77,b86,b91,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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

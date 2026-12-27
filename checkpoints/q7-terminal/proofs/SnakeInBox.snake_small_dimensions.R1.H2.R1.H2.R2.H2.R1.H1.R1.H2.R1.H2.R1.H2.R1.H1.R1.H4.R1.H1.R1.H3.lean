import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4301323)) (.fork (leaf 21442020302851) (leaf 22541666164743))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 18143619719177))))) (.fork (.fork (.fork (leaf 48933166587913) (leaf 14844413698051)) (.fork (leaf 41233498071043) (leaf 42334217707533))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 4210959) (.fork (leaf 79716807745551) (leaf 79720028971023)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 79716807745545) (leaf 79720029102097)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 46732801155093)))) (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 30238650343447) (.fork (leaf 47832447000599) (leaf 48934106112023)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 48929945329673)) (.fork (leaf 48930482233353) (leaf 693292364427837485998026162184))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 85214231748627) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 29140078370853)) (.fork (leaf 30239321546759) (leaf 727958917284696619459446849542))) (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 57727112241161) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374825) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95111044505613))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95115071168557))))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 66528305684533) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))))) (.fork (.fork (.fork (leaf 30239992635415) (leaf 65424633159703)) (.fork (leaf 100609005248535) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835412069279418597398)))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577832769376733023948816406)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 31339772813337)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 35738221977645) (leaf 68723839311917)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 69823350956087)) (.fork (leaf 70927023349823) (leaf 35738356228129))) (.fork (.fork (leaf 70922862583841) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430859288579) (.fork (leaf 46734412161093) (leaf 47834058006599)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523123271) (leaf 44535120453641)) (.fork (leaf 57729259986953) (leaf 812149115899509319876720754696))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 62129454063689) (leaf 66527500640329))))) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 4211019)) (.fork (leaf 4342091) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (.fork (leaf 4243789) (leaf 827006209981051255051862458382)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (leaf 4309327))) (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 53331750412361))))) (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62128917192783) (.fork (leaf 53331750412305) (leaf 62127843434513)))) (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 53331750395921)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 831958574674831012416107118608) (leaf 831958574084535202057401466896)) (.fork (leaf 831958574674898568059919368264) (.fork (leaf 4227409) (leaf 4292945))))) (.fork (.fork (.fork (leaf 4309329) (leaf 4342097)) (.fork (leaf 4391249) (.fork (leaf 48934106603603) (leaf 51132995624981)))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 53332555800661) (leaf 66528305946709)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 10] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 67626072629275) (leaf 53332555767885))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 70927023611999) (leaf 53332287299617)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66528037642313) (leaf 66528037642281)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 70926621089897) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792233005) (leaf 62129722695761))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428794531939) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 69827109511283) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440148023)) (.fork (leaf 69826975031351) (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4276601)) (.fork (leaf 4301323) (leaf 4325753))) (.fork (.fork (leaf 4358521) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 137997233135739) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997233119347)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 70927023841403) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4268551) (leaf 4292989)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4391295) (.fork (leaf 70927023841401) (leaf 70927023841393))))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577)))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 89619258433539) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 108311090339971)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))))) (.fork (.fork (.fork (leaf 4571527) (leaf 110510650499207)) (.fork (leaf 110510650499205) (.fork (leaf 970605443289509498214958530568) (leaf 970595771292620742025836265480)))) (.fork (.fork (leaf 4424073) (leaf 4505993)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 131405532487823) (leaf 4505999)) (.fork (leaf 88520417943569) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452539333066965942292) (leaf 1000319630567095617528907464724)))) (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4538773)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 1005262323854377006304043515926)) (.fork (leaf 4473239) (leaf 87421711769627))) (.fork (.fork (leaf 102814874558491) (leaf 102815008776219)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397525)))) (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 88521357615247)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123705863938193))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 1030033819615609697566438064160) (.fork (leaf 1030033819615609698665949691936) (leaf 1030033818471898054197563752480)))) (.fork (.fork (leaf 141302345244833) (leaf 4424097)) (.fork (leaf 4456865) (.fork (leaf 4538785) (leaf 4571553)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 1039938548413022026771641434148) (.fork (leaf 4424101) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 1044890913106860332580175134758) (leaf 105015642808487))) (.fork (.fork (leaf 4456871) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 103915460059181)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131403384938639)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131404458745999) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4555183) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4473269) (leaf 1084509830362486425114991837238))))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 136905775063223)))) (.fork (.fork (leaf 4407735) (leaf 4473271)) (.fork (leaf 106115288719541) (.fork (leaf 136901614297269) (leaf 136902151184567)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1089462195056333738122914496568)) (.fork (leaf 1089462194798065810292098662456) (leaf 141303955857593))) (.fork (.fork (leaf 4424121) (leaf 4456889)) (.fork (leaf 4473273) (.fork (leaf 4555193) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 139100906021037) (leaf 106115557138605)))) (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 106115691405495) (leaf 106115691405487)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691307167)) (.fork (leaf 106115691389089) (leaf 141300197744825))) (.fork (.fork (leaf 141300197744801) (leaf 106115557171361)) (.fork (leaf 106115288670369) (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232))))) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))) (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124808194449539)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377247941) (leaf 114912724066501)) (.fork (leaf 121510330736837) (.fork (leaf 118211393167559) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 128107668906183) (leaf 128106595147913)))) (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 128106595131529) (.fork (leaf 128107132035209) (leaf 128107668906121)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 136904835801289) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4538827) (leaf 4587979)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4506061) (leaf 122609439695047))))) (.fork (.fork (.fork (leaf 113813078204559) (leaf 131406606491851)) (.fork (leaf 122609439694991) (leaf 131405532717199))) (.fork (.fork (leaf 131406606491791) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)) (.fork (leaf 132507191877839) (leaf 4407759))) (.fork (.fork (leaf 4538831) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 120410953392339) (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234))))) (.fork (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4473299)) (.fork (leaf 4587987) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 135804653068487) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 123710025179351) (leaf 136905775325399)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 123709622509769))) (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407790235) (leaf 123709890977997)) (.fork (leaf 139103322218715) (.fork (leaf 123709890928845) (leaf 139103322218709)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 139103053652125)) (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 1178586625400023222798062420060) (leaf 141304224555229))))) (.fork (.fork (.fork (leaf 4424157) (leaf 4587997)) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 4407775) (leaf 4456927)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025179297) (leaf 141302345474209)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (leaf 4588001) (leaf 129208120270947)) (.fork (leaf 133606435217507) (.fork (leaf 133605898084451) (leaf 133605897822307)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643239) (.fork (leaf 1203352075904991068102371623014) (leaf 4506087)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136904835915977) (.fork (leaf 136905372803301) (leaf 132506789388489)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 1208304440340565946931072008296) (leaf 1208304440598833875863278518376))) (.fork (.fork (leaf 141303956250857) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 138004750229731) (leaf 131407411962059))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 129207851638955)) (.fork (leaf 132507057873069) (.fork (leaf 130307900154029) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127393965) (.fork (leaf 132507192090799) (leaf 132507192058063)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 131407411798191) (leaf 131407143362735))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 133605898215603)) (.fork (leaf 139104933028083) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576213)) (.fork (leaf 139104664576181) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)))) (.fork (.fork (leaf 4424181) (leaf 136905775538391)) (.fork (leaf 136905775440087) (.fork (leaf 136905775308983) (leaf 1242968575382764907675556167798)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4407799)) (.fork (leaf 4473335) (leaf 136905775554745))) (.fork (.fork (leaf 141303956300009) (leaf 136905775456473)) (.fork (leaf 136905641238713) (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163867))) (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 138005018271867))))) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725)))) (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4588029) (.fork (leaf 4432411) (leaf 141304224751857)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224751841) (leaf 141304224751809)) (.fork (leaf 141304224686305) (leaf 141304224686273))) (.fork (.fork (leaf 141304224555201) (leaf 141303956250849)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))))) (.fork (.fork (.fork (leaf 1267728283084202655529647472768) (leaf 1267728283084220674327277207680)) (.fork (leaf 4489729) (.fork (leaf 4588033) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1204243) (leaf 1220629)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 8 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1892455) (leaf 1908841))) (.fork (.fork (leaf 1941613) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))))) (.fork (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 117107719839761) (.fork (leaf 137998441078801) (leaf 138000991215671)))) (.fork (.fork (leaf 138003138699351) (leaf 9664815120)) (.fork (leaf 1138707) (.fork (leaf 11275427880) (leaf 12214951990)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 1 8 0 (by decide)),⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 14228217940)) (.fork (leaf 15033524320) (leaf 16107266160))) (.fork (.fork (leaf 16644137080) (leaf 16912572540)) (.fork (leaf 9663832080) (.fork (leaf 10939924496) (leaf 92368640737296))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (.fork (leaf 10200743955) (leaf 1335315)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 7 0 8 0 (by decide)),⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩,⟨(jointC h 7 0 61 0 (by decide)),⟨(jointC h 8 0 11 0 (by decide)),(jointC h 8 0 16 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 12080021523)) (.fork (leaf 12214255635) (leaf 12885426195))) (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 13422362643) (.fork (leaf 13690830867) (leaf 13825064979))))) (.fork (.fork (.fork (leaf 14227767315) (leaf 14362001427)) (.fork (leaf 15033171987) (leaf 16107044883))) (.fork (.fork (leaf 16643981331) (leaf 16912449555)) (.fork (leaf 123155503644696) (.fork (leaf 136349643374616) (leaf 11274616867)))))) :=
  ⟨⟨⟨⟨(jointC h 8 0 19 0 (by decide)),(jointC h 8 0 25 0 (by decide))⟩,⟨(jointC h 8 0 26 0 (by decide)),(jointC h 8 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 32 0 (by decide)),(jointC h 8 0 32 1 (by decide))⟩,⟨(jointC h 8 0 35 0 (by decide)),⟨(jointC h 8 0 37 0 (by decide)),(jointC h 8 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 0 41 0 (by decide)),(jointC h 8 0 42 0 (by decide))⟩,⟨(jointC h 8 0 47 0 (by decide)),(jointC h 8 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 59 0 (by decide)),(jointC h 8 0 61 0 (by decide))⟩,⟨(jointC h 11 0 47 0 (by decide)),⟨(jointC h 11 0 59 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11275624488) (leaf 12080930868)) (.fork (leaf 12886237248) (leaf 14228414548))) (.fork (.fork (leaf 15033720928) (leaf 16107462768)) (.fork (leaf 16644333688) (.fork (leaf 16912769148) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096)))) (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 123156577386536) (.fork (leaf 131952670539816) (leaf 136350717116456)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 47 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩,⟨(jointC h 19 0 32 1 (by decide)),⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩,⟨(jointC h 19 0 47 0 (by decide)),⟨(jointC h 19 0 55 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138549740404776) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 109963242962996))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 131953475846196) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 123157516910646) (leaf 131953610063926)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 13087801408)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 47 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 47 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 123158187999296))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 14228676692) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 16107724912) (leaf 16644595832)) (.fork (leaf 16913031292) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 131954818023496) (leaf 136352864600136)) (.fork (leaf 138551887888456) (.fork (leaf 116562057658446) (leaf 123159127523406)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (leaf 117661971955796))) (.fork (.fork (leaf 123159530176596) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 123159664394326))))) (.fork (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 138552827412566) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 47 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),(jointC h 47 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 47 0 59 0 (by decide)),(jointC h 47 0 61 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433163) (leaf 2629771)) (.fork (leaf 3088523) (leaf 3285131))) (.fork (.fork (leaf 3514507) (leaf 3530891)) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4137099))))) (.fork (.fork (.fork (leaf 18858770448) (leaf 19932512272)) (.fork (leaf 20737818640) (.fork (leaf 24764350480) (leaf 25301221392)))) (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 31475236880) (.fork (leaf 32280543248) (leaf 33354285072)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 1 59 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩,⟨(endpointC h 7 0 41 1 (by decide)),⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34159591440) (leaf 2236435)) (.fork (leaf 2301971) (leaf 2433043))) (.fork (.fork (leaf 2531347) (leaf 2547731)) (.fork (leaf 2629651) (.fork (leaf 2695187) (leaf 2744339))))) (.fork (.fork (.fork (leaf 2793491) (leaf 2809875)) (.fork (leaf 2891795) (.fork (leaf 3022867) (leaf 3088403)))) (.fork (.fork (leaf 3137555) (leaf 3285011)) (.fork (leaf 3530771) (.fork (leaf 3678227) (leaf 3743763)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 0 7 0 (by decide))⟩,⟨(endpointC h 8 0 11 0 (by decide)),(endpointC h 8 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 25 0 (by decide)),(endpointC h 8 0 26 0 (by decide))⟩,⟨(endpointC h 8 0 31 0 (by decide)),⟨(endpointC h 8 0 35 0 (by decide)),(endpointC h 8 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 41 0 (by decide)),(endpointC h 8 0 42 0 (by decide))⟩,⟨(endpointC h 8 0 47 0 (by decide)),⟨(endpointC h 8 0 55 0 (by decide)),(endpointC h 8 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 62 0 (by decide)),(endpointC h 8 0 7 1 (by decide))⟩,⟨(endpointC h 8 0 22 1 (by decide)),⟨(endpointC h 8 0 31 1 (by decide)),(endpointC h 8 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776531) (leaf 3940371)) (.fork (leaf 4071443) (leaf 4136979))) (.fork (.fork (leaf 4169747) (leaf 2302115)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2629667))))) (.fork (.fork (.fork (leaf 2629795) (leaf 2891811)) (.fork (leaf 3023011) (.fork (leaf 3088547) (leaf 3285155)))) (.fork (.fork (leaf 3514531) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 3940515) (leaf 4071459)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 37 1 (by decide)),(endpointC h 8 0 47 1 (by decide))⟩,⟨(endpointC h 8 0 55 1 (by decide)),(endpointC h 8 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 61 1 (by decide)),(endpointC h 16 1 11 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 1 55 0 (by decide)),⟨(endpointC h 16 1 59 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071587) (leaf 4169891)) (.fork (leaf 18858967080) (leaf 21543321640))) (.fork (.fork (leaf 22348628008) (leaf 22482845736)) (.fork (leaf 23019716648) (.fork (leaf 23690805288) (leaf 24764547112))))) (.fork (.fork (.fork (leaf 25301418024) (leaf 25569853480)) (.fork (leaf 26912030760) (leaf 29327949864))) (.fork (.fork (leaf 29462167592) (leaf 30133256232)) (.fork (leaf 31072780328) (.fork (leaf 32280739880) (leaf 33354481704)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩,⟨(endpointC h 19 0 11 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 38 0 (by decide))⟩,⟨(endpointC h 19 0 42 0 (by decide)),⟨(endpointC h 19 0 47 0 (by decide)),(endpointC h 19 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩,⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 26 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩,⟨(endpointC h 19 0 38 1 (by decide)),⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34159788072) (leaf 18322194484)) (.fork (leaf 18859065396) (leaf 19932807220))) (.fork (.fork (leaf 21543419956) (leaf 25301516340)) (.fork (leaf 26912129076) (.fork (leaf 28925394996) (leaf 30670225460))))) (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 34159886388) (.fork (leaf 18322210870) (leaf 19932823606)))) (.fork (.fork (leaf 22080307254) (leaf 23690919990)) (.fork (leaf 25301532726) (.fork (leaf 26912145462) (leaf 28925411382)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 61 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩,⟨(endpointC h 26 0 59 0 (by decide)),⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 34159902774) (leaf 18859163712))) (.fork (.fork (leaf 19932905536) (leaf 20738211904)) (.fork (leaf 22483042368) (.fork (leaf 23019913280) (leaf 23691001920))))) (.fork (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 26912227392) (.fork (leaf 28791275584) (leaf 30670323776)))) (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 34159984704) (.fork (leaf 2433091) (leaf 2433219)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩,⟨(endpointC h 31 0 38 0 (by decide)),⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 21 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 61 1 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (leaf 3088579))) (.fork (.fork (leaf 3285187) (leaf 3530947)) (.fork (leaf 3776707) (.fork (leaf 3940547) (leaf 4071491))))) (.fork (.fork (.fork (leaf 4071619) (leaf 18322358344)) (.fork (leaf 18859229256) (.fork (leaf 19932971080) (leaf 25301680200)))) (.fork (.fork (leaf 28925558856) (leaf 33354743880)) (.fork (leaf 34160050248) (.fork (leaf 19933020238) (leaf 21543632974)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 11 0 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩,⟨(endpointC h 35 0 61 1 (by decide)),⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691116622) (leaf 25301729358)) (.fork (leaf 25704382542) (leaf 30133567566))) (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 33891663950) (.fork (leaf 34160099406) (leaf 19933069396))))) (.fork (.fork (.fork (leaf 21543682132) (leaf 24764907604)) (.fork (leaf 25301778516) (.fork (leaf 26912391252) (leaf 32281100372)))) (.fork (.fork (leaf 33354842196) (leaf 34160148564)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 21543698518)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 62 0 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 59 1 (by decide)),⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 59 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764923990) (leaf 26912407638)) (.fork (leaf 33354858582) (leaf 34160164950))) (.fork (.fork (leaf 18859425888) (leaf 19933167712)) (.fork (leaf 21543780448) (.fork (leaf 22483304544) (leaf 24765005920))))) (.fork (.fork (.fork (leaf 25301876832) (leaf 28791537760)) (.fork (leaf 28925755488) (.fork (leaf 29328408672) (leaf 31610110048)))) (.fork (.fork (leaf 33891811424) (leaf 34160246880)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 19933298800)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 11 0 (by decide)),(endpointC h 47 0 19 0 (by decide))⟩,⟨(endpointC h 47 0 31 0 (by decide)),⟨(endpointC h 47 0 38 0 (by decide)),(endpointC h 47 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 59 0 (by decide)),(endpointC h 47 0 21 1 (by decide))⟩,⟨(endpointC h 47 0 22 1 (by decide)),⟨(endpointC h 47 0 25 1 (by decide)),(endpointC h 47 0 42 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 59 1 (by decide)),(endpointC h 47 0 61 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 23691395184) (leaf 25302007920))) (.fork (.fork (leaf 26912620656) (leaf 29328539760)) (.fork (leaf 30670717040) (.fork (leaf 31073370224) (leaf 32281329776))))) (.fork (.fork (.fork (leaf 33891942512) (leaf 34160377968)) (.fork (leaf 18859622520) (.fork (leaf 19933364344) (leaf 20738670712)))) (.fork (.fork (leaf 21543977080) (leaf 22483501176)) (.fork (leaf 23691460728) (.fork (leaf 24765202552) (leaf 25302073464)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 35 1 (by decide)),⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩,⟨(endpointC h 59 0 11 0 (by decide)),⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 38 0 (by decide))⟩,⟨(endpointC h 59 0 47 0 (by decide)),⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912686200) (leaf 32281395320)) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (.fork (leaf 18859655292) (leaf 19933397116)) (.fork (leaf 20738703484) (.fork (leaf 21544009852) (leaf 22483533948))))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 26912718972) (.fork (leaf 29328638076) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (leaf 31476121724)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4301323)) (.fork (leaf 21442020302851) (leaf 22541666164743))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 18143619719177))))) (.fork (.fork (.fork (leaf 48933166587913) (leaf 14844413698051)) (.fork (leaf 41233498071043) (leaf 42334217707533))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 4210959) (.fork (leaf 79716807745551) (leaf 79720028971023)))))) (.fork (.fork (.fork (.fork (leaf 79716807745545) (leaf 79720029102097)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 46732801155093)))) (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 30238650343447) (.fork (leaf 47832447000599) (leaf 48934106112023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 48929945329673)) (.fork (leaf 48930482233353) (leaf 693292364427837485998026162184))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 85214231748627) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 29140078370853)) (.fork (leaf 30239321546759) (leaf 727958917284696619459446849542))) (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 57727112241161) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374825) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95111044505613))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95115071168557))))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))) (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 66528305684533) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))))) (.fork (.fork (.fork (leaf 30239992635415) (leaf 65424633159703)) (.fork (leaf 100609005248535) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835412069279418597398)))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577832769376733023948816406)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 31339772813337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 35738221977645) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 69823350956087)) (.fork (leaf 70927023349823) (leaf 35738356228129))) (.fork (.fork (leaf 70922862583841) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430859288579) (.fork (leaf 46734412161093) (leaf 47834058006599))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535523123271) (leaf 44535120453641)) (.fork (leaf 57729259986953) (leaf 812149115899509319876720754696))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 62129454063689) (leaf 66527500640329))))) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 4211019)) (.fork (leaf 4342091) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (.fork (leaf 4243789) (leaf 827006209981051255051862458382)))))) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (leaf 4309327))) (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 53331750412361))))) (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62128917192783) (.fork (leaf 53331750412305) (leaf 62127843434513)))) (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 53331750395921))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 831958574674831012416107118608) (leaf 831958574084535202057401466896)) (.fork (leaf 831958574674898568059919368264) (.fork (leaf 4227409) (leaf 4292945))))) (.fork (.fork (.fork (leaf 4309329) (leaf 4342097)) (.fork (leaf 4391249) (.fork (leaf 48934106603603) (leaf 51132995624981)))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 53332555800661) (leaf 66528305946709)))))) (.fork (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 67626072629275) (leaf 53332555767885))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 70927023611999) (leaf 53332287299617)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193)))))) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66528037642313) (leaf 66528037642281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 70926621089897) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792233005) (leaf 62129722695761))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 65428794531939) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 69827109511283) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440148023)) (.fork (leaf 69826975031351) (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4276601)) (.fork (leaf 4301323) (leaf 4325753))) (.fork (.fork (leaf 4358521) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 137997233135739) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997233119347)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 70927023841403) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4268551) (leaf 4292989)))))) (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4391295) (.fork (leaf 70927023841401) (leaf 70927023841393))))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577)))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 89619258433539) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 108311090339971)))))) (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))))) (.fork (.fork (.fork (leaf 4571527) (leaf 110510650499207)) (.fork (leaf 110510650499205) (.fork (leaf 970605443289509498214958530568) (leaf 970595771292620742025836265480)))) (.fork (.fork (leaf 4424073) (leaf 4505993)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 131405532487823) (leaf 4505999)) (.fork (leaf 88520417943569) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452539333066965942292) (leaf 1000319630567095617528907464724)))) (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4538773))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 1005262323854377006304043515926)) (.fork (leaf 4473239) (leaf 87421711769627))) (.fork (.fork (leaf 102814874558491) (leaf 102815008776219)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397525)))) (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 88521357615247)))))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123705863938193))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 1030033819615609697566438064160) (.fork (leaf 1030033819615609698665949691936) (leaf 1030033818471898054197563752480)))) (.fork (.fork (leaf 141302345244833) (leaf 4424097)) (.fork (leaf 4456865) (.fork (leaf 4538785) (leaf 4571553))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 1039938548413022026771641434148) (.fork (leaf 4424101) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 1044890913106860332580175134758) (leaf 105015642808487))) (.fork (.fork (leaf 4456871) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 103915460059181)))))) (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131403384938639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131404458745999) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4555183) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099)))))) (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4473269) (leaf 1084509830362486425114991837238))))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 136905775063223)))) (.fork (.fork (leaf 4407735) (leaf 4473271)) (.fork (leaf 106115288719541) (.fork (leaf 136901614297269) (leaf 136902151184567)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1089462195056333738122914496568)) (.fork (leaf 1089462194798065810292098662456) (leaf 141303955857593))) (.fork (.fork (leaf 4424121) (leaf 4456889)) (.fork (leaf 4473273) (.fork (leaf 4555193) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 139100906021037) (leaf 106115557138605)))) (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 106115691405495) (leaf 106115691405487)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691307167)) (.fork (leaf 106115691389089) (leaf 141300197744825))) (.fork (.fork (leaf 141300197744801) (leaf 106115557171361)) (.fork (leaf 106115288670369) (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232))))) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))) (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124808194449539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377247941) (leaf 114912724066501)) (.fork (leaf 121510330736837) (.fork (leaf 118211393167559) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 128107668906183) (leaf 128106595147913)))) (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 128106595131529) (.fork (leaf 128107132035209) (leaf 128107668906121)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 136904835801289) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4538827) (leaf 4587979))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4506061) (leaf 122609439695047))))) (.fork (.fork (.fork (leaf 113813078204559) (leaf 131406606491851)) (.fork (leaf 122609439694991) (leaf 131405532717199))) (.fork (.fork (leaf 131406606491791) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)))))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)) (.fork (leaf 132507191877839) (leaf 4407759))) (.fork (.fork (leaf 4538831) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 120410953392339) (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234))))) (.fork (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4473299)) (.fork (leaf 4587987) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 135804653068487) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 123710025179351) (leaf 136905775325399)))))) (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 123709622509769))) (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407790235) (leaf 123709890977997)) (.fork (leaf 139103322218715) (.fork (leaf 123709890928845) (leaf 139103322218709)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 139103053652125)) (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 1178586625400023222798062420060) (leaf 141304224555229))))) (.fork (.fork (.fork (leaf 4424157) (leaf 4587997)) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 4407775) (leaf 4456927)))))) (.fork (.fork (.fork (.fork (leaf 123710025179297) (leaf 141302345474209)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (leaf 4588001) (leaf 129208120270947)) (.fork (leaf 133606435217507) (.fork (leaf 133605898084451) (leaf 133605897822307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643239) (.fork (leaf 1203352075904991068102371623014) (leaf 4506087)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136904835915977) (.fork (leaf 136905372803301) (leaf 132506789388489)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 1208304440340565946931072008296) (leaf 1208304440598833875863278518376))) (.fork (.fork (leaf 141303956250857) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 138004750229731) (leaf 131407411962059))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 129207851638955)) (.fork (leaf 132507057873069) (.fork (leaf 130307900154029) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127393965) (.fork (leaf 132507192090799) (leaf 132507192058063))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 131407411798191) (leaf 131407143362735))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 133605898215603)) (.fork (leaf 139104933028083) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576213)) (.fork (leaf 139104664576181) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)))) (.fork (.fork (leaf 4424181) (leaf 136905775538391)) (.fork (leaf 136905775440087) (.fork (leaf 136905775308983) (leaf 1242968575382764907675556167798))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4407799)) (.fork (leaf 4473335) (leaf 136905775554745))) (.fork (.fork (leaf 141303956300009) (leaf 136905775456473)) (.fork (leaf 136905641238713) (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))))) (.fork (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163867))) (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 138005018271867))))) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725)))) (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4588029) (.fork (leaf 4432411) (leaf 141304224751857)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224751841) (leaf 141304224751809)) (.fork (leaf 141304224686305) (leaf 141304224686273))) (.fork (.fork (leaf 141304224555201) (leaf 141303956250849)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))))) (.fork (.fork (.fork (leaf 1267728283084202655529647472768) (leaf 1267728283084220674327277207680)) (.fork (leaf 4489729) (.fork (leaf 4588033) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1204243) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1892455) (leaf 1908841))) (.fork (.fork (leaf 1941613) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))))) (.fork (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 117107719839761) (.fork (leaf 137998441078801) (leaf 138000991215671)))) (.fork (.fork (leaf 138003138699351) (leaf 9664815120)) (.fork (leaf 1138707) (.fork (leaf 11275427880) (leaf 12214951990)))))) (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 14228217940)) (.fork (leaf 15033524320) (leaf 16107266160))) (.fork (.fork (leaf 16644137080) (leaf 16912572540)) (.fork (leaf 9663832080) (.fork (leaf 10939924496) (leaf 92368640737296))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (.fork (leaf 10200743955) (leaf 1335315)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 12080021523)) (.fork (leaf 12214255635) (leaf 12885426195))) (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 13422362643) (.fork (leaf 13690830867) (leaf 13825064979))))) (.fork (.fork (.fork (leaf 14227767315) (leaf 14362001427)) (.fork (leaf 15033171987) (leaf 16107044883))) (.fork (.fork (leaf 16643981331) (leaf 16912449555)) (.fork (leaf 123155503644696) (.fork (leaf 136349643374616) (leaf 11274616867)))))) (.fork (.fork (.fork (.fork (leaf 11275624488) (leaf 12080930868)) (.fork (leaf 12886237248) (leaf 14228414548))) (.fork (.fork (leaf 15033720928) (leaf 16107462768)) (.fork (leaf 16644333688) (.fork (leaf 16912769148) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096)))) (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 123156577386536) (.fork (leaf 131952670539816) (leaf 136350717116456))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138549740404776) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 109963242962996))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 131953475846196) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 123157516910646) (leaf 131953610063926)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 13087801408)))))) (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 123158187999296))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 14228676692) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 16107724912) (leaf 16644595832)) (.fork (leaf 16913031292) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 131954818023496) (leaf 136352864600136)) (.fork (leaf 138551887888456) (.fork (leaf 116562057658446) (leaf 123159127523406)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (leaf 117661971955796))) (.fork (.fork (leaf 123159530176596) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 123159664394326))))) (.fork (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 138552827412566) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))))) (.fork (.fork (.fork (.fork (leaf 2433163) (leaf 2629771)) (.fork (leaf 3088523) (leaf 3285131))) (.fork (.fork (leaf 3514507) (leaf 3530891)) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4137099))))) (.fork (.fork (.fork (leaf 18858770448) (leaf 19932512272)) (.fork (leaf 20737818640) (.fork (leaf 24764350480) (leaf 25301221392)))) (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 31475236880) (.fork (leaf 32280543248) (leaf 33354285072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34159591440) (leaf 2236435)) (.fork (leaf 2301971) (leaf 2433043))) (.fork (.fork (leaf 2531347) (leaf 2547731)) (.fork (leaf 2629651) (.fork (leaf 2695187) (leaf 2744339))))) (.fork (.fork (.fork (leaf 2793491) (leaf 2809875)) (.fork (leaf 2891795) (.fork (leaf 3022867) (leaf 3088403)))) (.fork (.fork (leaf 3137555) (leaf 3285011)) (.fork (leaf 3530771) (.fork (leaf 3678227) (leaf 3743763)))))) (.fork (.fork (.fork (.fork (leaf 3776531) (leaf 3940371)) (.fork (leaf 4071443) (leaf 4136979))) (.fork (.fork (leaf 4169747) (leaf 2302115)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2629667))))) (.fork (.fork (.fork (leaf 2629795) (leaf 2891811)) (.fork (leaf 3023011) (.fork (leaf 3088547) (leaf 3285155)))) (.fork (.fork (leaf 3514531) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 3940515) (leaf 4071459))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071587) (leaf 4169891)) (.fork (leaf 18858967080) (leaf 21543321640))) (.fork (.fork (leaf 22348628008) (leaf 22482845736)) (.fork (leaf 23019716648) (.fork (leaf 23690805288) (leaf 24764547112))))) (.fork (.fork (.fork (leaf 25301418024) (leaf 25569853480)) (.fork (leaf 26912030760) (leaf 29327949864))) (.fork (.fork (leaf 29462167592) (leaf 30133256232)) (.fork (leaf 31072780328) (.fork (leaf 32280739880) (leaf 33354481704)))))) (.fork (.fork (.fork (.fork (leaf 34159788072) (leaf 18322194484)) (.fork (leaf 18859065396) (leaf 19932807220))) (.fork (.fork (leaf 21543419956) (leaf 25301516340)) (.fork (leaf 26912129076) (.fork (leaf 28925394996) (leaf 30670225460))))) (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 34159886388) (.fork (leaf 18322210870) (leaf 19932823606)))) (.fork (.fork (leaf 22080307254) (leaf 23690919990)) (.fork (leaf 25301532726) (.fork (leaf 26912145462) (leaf 28925411382))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 34159902774) (leaf 18859163712))) (.fork (.fork (leaf 19932905536) (leaf 20738211904)) (.fork (leaf 22483042368) (.fork (leaf 23019913280) (leaf 23691001920))))) (.fork (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 26912227392) (.fork (leaf 28791275584) (leaf 30670323776)))) (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 34159984704) (.fork (leaf 2433091) (leaf 2433219)))))) (.fork (.fork (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (leaf 3088579))) (.fork (.fork (leaf 3285187) (leaf 3530947)) (.fork (leaf 3776707) (.fork (leaf 3940547) (leaf 4071491))))) (.fork (.fork (.fork (leaf 4071619) (leaf 18322358344)) (.fork (leaf 18859229256) (.fork (leaf 19932971080) (leaf 25301680200)))) (.fork (.fork (leaf 28925558856) (leaf 33354743880)) (.fork (leaf 34160050248) (.fork (leaf 19933020238) (leaf 21543632974)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23691116622) (leaf 25301729358)) (.fork (leaf 25704382542) (leaf 30133567566))) (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 33891663950) (.fork (leaf 34160099406) (leaf 19933069396))))) (.fork (.fork (.fork (leaf 21543682132) (leaf 24764907604)) (.fork (leaf 25301778516) (.fork (leaf 26912391252) (leaf 32281100372)))) (.fork (.fork (leaf 33354842196) (leaf 34160148564)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 21543698518)))))) (.fork (.fork (.fork (.fork (leaf 24764923990) (leaf 26912407638)) (.fork (leaf 33354858582) (leaf 34160164950))) (.fork (.fork (leaf 18859425888) (leaf 19933167712)) (.fork (leaf 21543780448) (.fork (leaf 22483304544) (leaf 24765005920))))) (.fork (.fork (.fork (leaf 25301876832) (leaf 28791537760)) (.fork (leaf 28925755488) (.fork (leaf 29328408672) (leaf 31610110048)))) (.fork (.fork (leaf 33891811424) (leaf 34160246880)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 19933298800))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 23691395184) (leaf 25302007920))) (.fork (.fork (leaf 26912620656) (leaf 29328539760)) (.fork (leaf 30670717040) (.fork (leaf 31073370224) (leaf 32281329776))))) (.fork (.fork (.fork (leaf 33891942512) (leaf 34160377968)) (.fork (leaf 18859622520) (.fork (leaf 19933364344) (leaf 20738670712)))) (.fork (.fork (leaf 21543977080) (leaf 22483501176)) (.fork (leaf 23691460728) (.fork (leaf 24765202552) (leaf 25302073464)))))) (.fork (.fork (.fork (.fork (leaf 26912686200) (leaf 32281395320)) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (.fork (leaf 18859655292) (leaf 19933397116)) (.fork (leaf 20738703484) (.fork (leaf 21544009852) (leaf 22483533948))))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 26912718972) (.fork (leaf 29328638076) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (leaf 31476121724)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,29856974738307892275596510602104835,36348583872420101510567642270797832,249914984625695158228834904699001540618,337644439144631823594504201035474407437,26611551472501694385986224773140495,186104251986542214890497141950568992784,305741587804228498985678562294759821329,186104251986539797038821883895200616466,43974660955555465882030788471492627,204715715923834479875035254791665913878,26611551468874179003327384360587287,22717804197570936019325552790081562,38944762041267400733681391961640989,252573765106100831984798803976665862176,4536095224758256227553485590561,36348583891762914624401709066096676,329669314529127012267222960764056244262,249914984625695158228618696732784168999,2177945403340812686520137377560824216293418,38944762046103104174287087970193454,22717804196366732980586534314741810,233962301564917945434038904101108486196,204715716399240931661029344854877540406,186104251986542214742670987781759832119,4753999269073820604872522731576,180786691055414826934773596026428461113,22717804196366732980586532435136571,3169205089899514502266808700988,334986226631124635566015735788138663997,140940972094,145237708863,110339657793,3644650234838908657026756776002,297766625527204496884829708158133866563,337644439194149424428049649083057311814,3644650234838908665822849798215,41216362200273177183272971102195786,36348613544294680262263128614473804,337644682622678749505226878858565652559,2765985238665621959419466316736701247262801,147387617362,42269670743487100654289191162679380,29856974738307892383682901658996821,149531234390,146314006615,139865002072,136650199130,20122051957483014270628282619662428,212692057483959033993285391561339703389,212692057414605377573633345066795798622,310722272073888647323062369,310729355623630548272943204,133428187238,140938743911,262366567959297537872760937,129667797099,334985983202574757716887362800646361196,3644632100508856551023087980653,30506011848043778176203174583111792,3268289863133344097525284802673,304677643984648196863725683,28337441763843861024885,28558900489821458316007685877665911,37929982867170267762812,212692057929625910616795628322530791550,329668097554835392535778668967513034879,233962301564951795799709967101868380289,233962301564954213651349200758264303746,39674790119581311752153971198857348,24016036964035254214812402073211013,25962752021863400093065534578921610,212692057335377215059369014069516308620,36348613611995264012430942070116496,196739374274607258476200181022851895441,265862232723678548598829126245079847059,196739374353883778023159022993400926356,1611688954707015909566456712245478370316437,212692057483930019773614647058216292502,265862476172014914599720371987679809687,43162096766047774152942870219264152,244597423605431251298635693903765213337,180786690857339584946068513693184037018,253903155380969617994779996593158066332,24989711405599679323150328854581408,1687966048854480099623108216665793750470820,204715716399240931660975290657521897637,285803329997958015855437189731939979431,21251964278985277608105,119644556286174483091781704285918695598,30830530399284353119650688324735151,2376999633872701353405465596081,19472826683277828616282529069633715,12332903453238093325509526112276664,41216362200273177273388948142854331,128285836808416878738770944543233773771,1782706200384914396352170004688,5885348647600567178528862163344982575171296737706725445858,32778473683436808865907523606647014,32940435828060225742544479585931495,33265310942300775141890164678824168,32778473654422589195156423413698793,32778156741772532137806049237897450,31317961906845500442008207579779307,37808808416700183469757949964554476,37808808416699888321852770611728621,1782712243390789063004150403311,3723878398533908730527130325234,93547390294867470879470130065559219363692431905017,18256317964718334359069113681285376,1225163409777651355497470777062224149713161,186104251986515615127724256599308767498,12332348817410587566824342495006992,36750328190870162608401,25151990491887668129863527463325971,265862476172014914599720371986606067988,11285157199994714334992900443367684499992318253,16877015066798867961951534610649392,337644439194159098196006006725696950578,1505481382111040180887931162937,13631284735034704805024982894743871,124961631004007108581960578077083406662,3410770618190071538015364611872230825956526511829579715111442444292442,165503815071903326696741732516450898295,15543196621289351453534253586254486114692846730686179751995850970308815613689145168350,766338759793808071602232499691321124545004275092263402,4961051484135266142830997412770551465693341203372088069731505016410623]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 418615059510197828509900370837565085237414703873606814779688370599059210270528183496778511133773136003968838601659519150907741216203843927313137094445382214289078512508620381670245860741914517490278837018669171801046352088699007517721927642460911972511885911793835267534794522882944631011157802222911696444576619919141987504189424817637025117783473611211042303892982768495098877856345511513187619691908885587406307405765974338518352268804071442796067627287972881571794649508786567497575403321800816423612151816564431510461172725386337094056941913295319975555137739159215427824967585596733004681907228552598668498263697529765185070804049524318750364499006183974007128205156552685455554895497345254681457131813272023644164736717929112495316794644746809711810337359067379650934642559692782036205487313607578697911159751002528281103416830107300232828906848399592753309885556382228017771077639575286582328836964337942859423663508949394287163647302694335971646052979686231450425423408815974948265764809654669724755137685367773458830895087549770876453289954077541918282481908922192102986713624270253244037148289332178552534027389862037613790335718016271023928593089046328150177987354287778199920033923718400246540715791977564132291591118279547134147360810791773383966073395538769013838298341359519594269007914145616544482191977376562365119831664586568152406296780736672530249805886622029113162008425390670014035168975617080684852437775224721832760378738593120114961412746461383804975122426578532518740161559542748398901570881830813908882126233170841423342139929117248537273042191762303951629355969905246150900264042082217239252622420353422436311736544854216266233543393767781070083707836434779975462341844106078030813900539263592239253823225668345504744391856242976487562691845141807328885649252915081889957154315402150000735522699352174758696982500124193201606811850029822803344633605392204515851025366569034549988296870114655157091643219521868300775435678772334183727976897600161474243513070977786499736959412999118657238736979009191145200974222746087240746820242867004098759636124378358860485063041086607424760767220904671304078397099309502930509859994353745970972550158902777111336023236328893234175658389689303249509693164536280899214543399177131230388946451243665256892542067593250762524952722854085705119714428953491094512106002894174502668085175777980927541555650411552307235387747605174448674977342574864625950091452102749360774853393308924548265674764306624763316407811656611052839515736896440143437464453704062936512221001263638505647020647342126381285670870237784236406509790960272705427022610482891148169585177503081520213630905812077998705416379332470659773907260871049072848775233248306597987817892003693748883916338673412800294858401468329556505509665278759854657704580130687352272276282084936873995530026821079364285163295475038946051577348029480743308737220455460325916649263108589827779480366012694027956772364341888203194403958886744115167325585388872608530583236323448577270427929954108060744616448214512248905088489821907264069698923637059134258044327047383103473851778692525950511983936609046139007391307669331344889593962184523057429492749596232320846545886804608814242208633151444901000963476853475794886748972390436055271551713013752155322503728162530395944536931584590951160880856957030)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [329669314529127012267078777397937967635,1505441481507866366797620023897,319035490681676628510171989515533554323,297767842154862020708585894520412967577,1802583359596551916773294838464,19472381021237794296607379364090633,6155247451748783429617793649386225846113739290968433201933,212690516010896621932307325074059301659,25962722349988821341376621411570476,50423787124726033855428965575771962171258304318909365950190408,5934523216631897545218722287661325828012691576040091915082,138792768331,244597423605431250413191978365706736461,265862395022569459364472591800288678734,32454242362093741088905258800255825,14605048363887233698891799113864020,413056799899791444752029002563769523745843775402867891069337572187,165503896270876055057247305765144859485,2911758290802637286683556647774,15239476711329672105794592468051146847798088136070399519739527249039566733712489026480,8377990932612308680701855589004259787964676672455384128126916151616336823937067359800952073851847,8544970847654602938527676292741956914044024946417816292602392526533915495481564916803024663450574,4575694797429831507103958143957,11463938866546901962296727345248313095223874525,22717804197572706780649241734026206,1505441482835941850517021496290,27720446665017088619015264666953702319527172960659118001603547308358734843,50421972644017510345706665352022646956138429984907054750471165,7847299131242260893202571573179417192176842268444405142527]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 31764556249389929953464812449101450399394556405233176700429018292349789227994101325994670039487260184094011749118085767197307346994346472995522883263428848756265472836395780485637836171928896397116092860095143279763400475337347562806116242175949039557014155054960126625967258474411902259058678759363146114888755890238529180623278988407415251060530809557943959316816296364710882472893662645486131713212079423453074875028061448874282029737491358911888201188134933547228110125030742380152740330087763645658576056058346420275768484158725891773499520111952332277704331560495612261672958005634098422102953590441941057082910806751276545775088879256655926999529441372083742903515157257065670316972202537643275555395727231112353472937721072220697593240791579552231077996903811531757650725698012037639141714323788644793274293909786466488253173916768552000375307796376574481159795403572523536358416798431498624893377978471517310084671760268713693708532059704859323329158618590479744665944492069132866333061488979146402618779407571721157138588930451397585037172228217855251048098104265016255300750257627413560836157782123226120014880989167737310517905224238126452387321689683176434621418131631840921001947297134043887701689675005628093585709909152042252336480952270149568947870974382849715662993385276268270658417971639094137438104839393623305988385236895115999554126040768941181563638007155412266676740849531049854001323358799806518838714899398906804755815426687344331804170783767240666506245376570686425849975223929817958094403422869444496034483080951244357304255684152988900033541792804719955409496988560242821602420202655019664182554853937009340884671575384729570451622653636737969254079693792682312251127241941454483661584637538775349619004384952259829032585810259515191024083563207140112073384623858987884752845579806977799624264378826610206440277187154118477833026469216794276197676946156610159854157153500912468845409735945645263127791066460590612905730585671397757930512156919180350965701861448126429513751561359454838336416850141646441216681954216654939310229105329257836907512441240499310379097949815438095145242818276826920397866822183752972281415319802907356184949408921294092527910340513528090652282050194615084081162367209943276040561330518698877049887146108730644184648145699699213697344181478427697999365919699618485877526002073620903684526394901862998305650228647408780416128943999397367618015367130971189205083294111140724665068347882859389270447845915856538804630963185803084414117551513820697116326887853122229372581012361506486064218078884778258633984954817204422707791051784085371915737497377793852768731672929932527173445406126062620524825218522973475611433076849257590989096310242284389864818788547976539957985601866568218114706166823202407900501241319936635491401111165772759604865651586482814965571392662104948290671217824429300362609635438702056303239227772173)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [41216362196644038415075866221909001,225985959678009861941595997354538439690,25962752089568706389893164498195470,4912455596463784758257670165520,38944762041267400895810977473238033,148459852818,50421972644017510345706665352834072124734208709081667901428755,6155025957521668743372395672854327021012991941515363324948,25962682735907564155164629111149590,37321971159045143031472553543996440,4437082994599965164110731023385,14605048363895055118379051963749406,36348465030176330186136438178845728,14766852084827504512073304140518434,79660492936459243168279190775188774686678399423524,305741587853746100557093773290724791355,6155220518465949107287384861194798850266632578911575315670,2341300881777161219535163002771723456517436,38944762046103104066176506045404628,20771604159087422911487507434149333,149533595104,337644439194159096572332202881644893665,418008581346905616570153004377952446440848367042849414711504639469,229802647729124444250455057359051546523946222238480227276214188920849463088631,124843189801501443844886557128859088578405533589229863402289118824667871916824128821237247]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 736601846822308519961003034239904756994033124601785091566353044695183291821106885673447182905721947909758185315261067902630898692803881104724761738487588982996901971335628015598720586120692351902482874048152953078754241835277938981875478575164837789735856684835257204139101377922310555295696789486880615900745160766981598792238431528067037485454971211786589316096581721427967374586434187238383700555040711029282497772486271410741841420235194427768642945932757132721689963357272114624655235193567441014313013185377226522670559296607070175585188994954523753557322376265948931291121303774063653845583344723188429357970276612861581335080526334154360876755473768980200472538731616504573536716409089403625103059903598695028607541337095680515998237181669202463298598532581594922040259526204595005105056007624298330001154488215360407290126333140153834855405328463147009756511992319157175836655579518493812900083974690148058918749627018526542551123367364328078512021888928012918847366897821573975822763856917643986234308947380838141663808687376767439800266284534336993731526195692576522358255168939801354924513252746562338264664186097034080623144717682057389630338117805566057030819788938017298997433133525827041485079540026570593779310531910809404882956169734560606494748269601788849205587684668017576472337541535829258190734945136925781930504221938564823954860755130118077095833177227262302298795162691026939299103656749354048849719517732567714045303307530363542908672733411748874268161070901781091012213165578471712308074571777700211078925198422425864537333103962478327546527564369812777407661025443702031270863704188607501153474992824232360288047710308510030662536701601018388244743516449173905545346368003812962779624085964634834029813259286007584869918803055282456459514197607975746996659023475036104921752335078007606328780088774834616223096824754059496080520869187759528414772666516495148513788084335011648790748164767353919454305462089475221834490069211052938718866846613556632800738407815094344242020007750344494375729873498826087864051055279967076397547116044680176979452873053503414105552541736526997957829805359498733624379482185355220063017098474547029778072293110885619222140770734842012042635116162924353743261264247697451462921590044172069060862174933285710275162119339391154843978180515884329829615200803584217733971630876018273926564204939258277875493419458092946004533238372914246752205582911689568082439821072786755935117097704773756450407541986611926486226552201706334889147479815704060383257580368795549754255295561000533423664517030201556338489951814179039037155028923446574754664514191545795884235860783567067875783590798282493397184242308274767558014998859928468059617210111566235292290871266979042957146795345834104173787357488881295756273042870155463783691456486742422890513949858614452139187181920250812431865140316801352706164203883630159335002969165454790878199548128)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [50421972644017510345706665352022646941631320239607895247918644,418008581126031702856529605731540828318141645882047977222951769657,34887794776707811614253449079100994,418008581126046669364269787423761605738959667744295660126185035371,418008581126031702856529605731540828318101751330000694460186465939,25962752089563983807211123655054997,4952060006904763897976056321686,22068687848796335998934887491475096,3961659608259324773984574609051,42594189297145527381072347183257245,35374632025900666463176820036081311,4001278525810157332264101975717,4001278522268382470111868065450,4912455596463820795857493038763,244587769029903480873579303445681706670,45191130075743243011988127459415733,44542568424457712653901311507502776,41945152189828673927506035142104766,4021049295417508025212949075649,416363076617914997764791393537212502624982666956253239169484691138,4555904682500627811459051951811,40242687689799242288995239051302599,30506011848044368562085525836175048,44542092968426389558421815418263242,28558900526089675608296528441284305,30506011848043777671793419247851218,233954513109726621992815307437795219155,26611551472501694331934218119288532,253903155380969617994779963607809234648,249905249059177049409469909313231001306,5031294213457524220588436395739,3486193907448872446047302981340,196739374353872897248060642359234533086,30506011848043777960030392468936417,2384862337841872064374718752991332957624034,44217812128272677170821680373274340,44461201043516497215909047388706539,44785719597174923942692203409282796,43812262964150707576747827131455215,45110475893359959425771834543511281,45434994447018386152554990564087538,138790016755,138790803188,138791982837,138793686774,139865790199,145237972728,145238628089,145238759162,145239283451,145240069884,43893055861109536104855503377110781,43893293574614250444038524352698110,146310600447,44217574414767962831638659397687042,44218049870799285927118155486926595,140937828100,140938352389,142011307782,142012094215,142013339400,142013404937,142014453514,143087671051,143087146764,143085049613,144159577871,144160364304,147385390865,147386504978,147386046227,147384342292,147384407829,147385456406,147385521943,147386373912,147387094809,147387553562,148457953051,148461098780,148459788061,148458936094,148459919136,148457690913,148457887522,44866611522084816285204971438839588,44867086978116139380684467528079141,149531694886,149534316327,149532219176,149531825961,149533726506,45191367789247957351171148435003179,150607009580,150605436717,150605961006,45515648629401669738771283479992112,45515886342906384077954304455579441,45515688248320401180953658309941042,44217831937731452542039522345359155,43812342201985809133755960339601204,19148456740462739700920832449976117,19148456740462739700920826275927862,44217990394058842542234905365321527,44867027501375695995801217406474040,156867078403699560462169804471293450041,156864482255270293048355539223127791418,44867126597033394993196376687580987,37192095212952838641468,50423787154661241454383979504119937558679316004288401367996221,1505413674000315851896185263934,25963197756440607443559670334101311,40242836246231619887554211526121280,26936753373896771997326899487872833,4001239836642154801978277467970,37159692081219635016118158491752259,309729758638744421959111174731772565316,309729758638744421663963269552419739461,5031294213900534324130001360710,24016036898755768802897241121265479,4555910727129671834804542805832,3169281252668872081673844430665,4437086614293784211702045218634,30830500683885788332523516058834764,3486193907448908483642562451277,3723878398533908730527935633230,3723878398533872701730916669263,3723878398533908756916214699856,5070913132336810622118589896529,5070913132336882697309108836178,3723869935610413541557664487251,3763492480381300689683561191252,3486156430305742534773857851221,3486193907448908483642564024150,3486193907448908474844321945431,3644650234838872628229737813848,3327718237245794467389037352794,2674044787859293618926168250203,3327698894432680633322242053980,4753961791930654664802058639197,4753999269073784576075503769438,3327718239459457803828834080607,4516285765982939033117443495776,4516285765982939033116906624865,4912455596463784758257938601826,3941850147122770305940413683555,3307908780684068547398021355364,3307908780684086572792720856933,4991683760158784831759117457254,4991683760158820860556136421223,4357848779192263241168394655592,3723878398533908756920509667177,3248480404358026903089242707818,3248480404358026903088705836907,4971874301531059630702225725292,4714380351965818014969986160493,5031297842006212819711761979246,3882383085170482968103345067887,4991683760158820886948710455152,4991683760158820886944415487857,4991683760158820886948711503730,4516285765982812925730270484339,4516285765982939033117445461876,4516266421989107470946063882101,3288099321908733349558586054518,4555904681762703998716461062008,4555904683533645479585176229753,4753999269073820613670764812154,4753999269073820613670763239291,4575714142308998702819847903100,4575714142308980677426222143357,4753999269073820613668615755646,4912455596463820795851050588031,4912437462133768681051288770432,4120135278462438790265752262529,4971874301531059630702224676738,4120135273887592216790255015811,3882421773158037992859834128260,4714346501600092891192249685893,4734189810298395324043813132166,4833217762395335503453114079111,4833217761362263787724288038792,4120135278462438794663798773641,4437086614293820249297305212810,4437086614293820249295157204875,4357848780225334952491657992076,3169281252668908119269104424845,3644650234838908665829293299598,3644650234838908665829292251023,3307908780684086572792722691984,4555904683533591429792578017169,4555904683533645479586786842514,3248461060364195340917863094164,3248480404357900795702069696405,41216362206317068411627154429089687,3486193907448908468247252178840,36348613611995264012428742509991833,40242687689799242252902669551703962,196739374353883778023249103783383537563,196739374353883778023104979797872482204,29856974723800339592255804840253341,36348613544294680262278551577204638,29856974723799454148540266781775775,3169272794910591342927906903968,29856974723800339267996631669577633,265862394982951749853871815225852303266,25962722379003041012127721604519843,4555904684271605314527447881636,40242836246231324739633639013783461,37321971167507623768632019378083750,41216391921713714539212265485670311,4753981135186490356633856153512,30506011848043778176238358955202473,28558900489821458225922484426282922,40891843652658051479112226904381355,40891873368057206489992155247581100,28558900523671823896985485186176941,25962752096817538851015082238056366,28558890615315806443588754417817519,168823957093254055133703095283208956804547094124464,175400714450346771851381695739424308123924785665969,85507570030469993820345026951931635611155334535091,30506011848043777960030392737830836,30506011848043777960030395153749941,34888101768912445249870628528560054,26611551472501989533895802172479415,3308016377443467717803225061304,38944454997077481061004461380474809,36997412994932974555177245632370618,38944771949623418457329287430150075,1611692281590177674422203279296878770132924,265862394982955378107340423002442962877,265862476172014914599450145013847562174,30506011845625926320801142173079487,37321971167508361692587715123877825,34238985495089327314007140776122306,2989173914187854245146731003951054118819781,3308021213146746178520291153862,886073374391403111043590286459438851384822646024968137,47488005385650867809738783000436189590894863530493219662232857285398632400,36347989610424589072672802137446353,29856974738307892383680701829519315,364226159017851684748678645383053285333,91714892801540740355956259979051239932860737853401,265862395022569459069324686621476657115,265862395022569459364706811967606888412,30506011840787713996911619969030109,37321812696675042520708286523021279,4516285767311230720409044391905,265863855375867962913309200399693518818,37321812696675042628810070742702052,11770942771933746296432997688884831961569813430539111536617,372203474579307724337596985681841821675,3308021226281116220163967358956,3308021213146746178520289318893,244591987919657472651178308204752181230,38944762012251852933385782236813295,40242836246231324307301269732038640,253903155390880393487528392234463107057,163707363415856724000925370810305104239307542403060,38944762046103104066194100110497781,212690516020836410021178806148493481974,212690516020761455292052988652118087671,38944762012252443301271329315493880,1341079759840499971006083916684386130050996685400184825,30506011848043777960030392469329915,2983763960869636727382828469297625650796540,28558900526089675608276736693770238,3961659608259324773984574412799]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 291263807958618993404970011282869770430848029201246730506864019207933297422973163454146922147530143495035617459498031777423769770373282064989567207456733174949082606501397749726340684196080109929096065505517317124174031107548574582261682693764894894735650924601046216724124935311923413099442537615672160659794897628082970976037284347408788724685328249488339588164964416973887035400889832508958418843530402561426475678555322030032168674475863927963879173968425311631317945239012155780368205904913782840417002344419467801125498601294826805967579170972251570363099042297796684290169196687821560612991856354425339363003021198294632270586440902535835177549579317682864920497791006952390834651800592131252307115233448960461943330924011991912149027092221339634870457550970695492178917019566542336643801297751709281022127617268130057220396005320853689614434900924133305592490613370281673069498489523408608884710056468695420482867670327994399159753113281405013734732514898288616450657088489635725897811703167600467174443582621223586597644742839852229704840551229710696303913307317769328665027982568950712274095567533843828146978256897053055362429900635358758320803019062595674137622458403561704705329600612102746898264562032499860239884644908182458228119376157804647958839609286635786137503905786157751884362479913758861579302323051597449222028016034573628975641816299455599479029716099498448488827611398466326192678294412397252515414504915570774039084296110046740445966363528135759915513621479213532039380202258489229910332331515772058830474483586527380502309923988598512029823602747925470918606779799872094547554234245879961090497609357260751568909927889264728886255285034904894898186826707438210469632177894576289823338358365960839389439043925092012644758959518878101843837533512615925146611214079396420483646257345231898943271416610528375024578647381758779458932922303282541967061197883517985604135316604594680303043151451850139025085375092371368622222511999287603279559993945223248367852780977757418590127327166063428216389353147765545099486367355729045847735050738678290360204454783439299429425906910230395498210897967475392381678633852200235000391107947793670930910701110305871336373876069679488544551129478336816308855350222313819450249580968536383426931814719535781764891268685718020517317980263884864322646182394017523454818154991691051515253771259176675651689541004747857401123566933914902384754743000547123793579539668217798339384061473013001550046696627630132836460159969318982222474683777459640695005366466352719288997610422528307807979411236307024359771234090929333700995659783856221823581448641274065272345102846814562775780795016240050822180881407661019523887536436105912962219134485441453899090402889215575667629158792712188983758760357130728492397503862825326017890282843453969864735764087805840348486914513188732488450012063807359597729830745039282193165612875538841577566924518145792602793197688597622639609914163769355123006738335661592209450461358331495609986432368256155008359295107044103339472013245709059891477593544248265591234587319884061214397188486093729509801900064306212876338553013917855322681237431476208273122716679860481918132057874368489314993333888634553885198524434261304076386739845733319182642902905858386018219722956711298844204117161976265616937545927762159461444680241539438760286297727650923254961722035437562912775694095693277075384112543444769715687237078240301502301624821501232278553890223965683987810791711756367756652615100251479507081628294739876521598732909483100793979901019403966035545927579251039565719469836773086754108043076647610853107220054315904684973836168255318274392201364849550554663990696033751733326144432973924174086708654045549401641699382552268516447517396041786019709402386292830580124179828647091093857136030817495450892427146260807712176429162036685207044447874103089952448551151235583614748741324100642272447061798874823753055158124198081988099408008156849122666404498572373437974945406639824910376487467591139485236096268707591092986179465188542113783342985368983476)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [364889393821759551409513062005471811584,364228999129663235844817212244012668930,372864761796469046646935904367153879044,416363076421755568533957488977645265887514107243790423416812181511,38944762046103104012139907586725897,37240900967143111301280301044537354,25962752094399687139712835882326027,265862475865002155865607695309296113679,41216391921715633288841700593539089,37322139533397595678552304642299924,366885183194205914126007423695959201816,32453905642403350847595833979312154,372203474559489802933572223882201471004,265862476172013705378482625205320030240,37322139518890485843187749662103586,29856974723800339790418585684842532,5031294214637899650934769096743,4575714142308980684023291910185,4753999269073820613668611594282,24016036887872780005138174390310959,32778473660467661069167947305031729,303081509101040877041981006692003092532,36348613616830967416983647238527032,38944762046103104048166506657519674,4555925234239507208155616024639,41216391921713714629284258033080384,41216391921714895220887385137387586,36348613544294532688325962169227333,40242836246231619437187652528805959,886073374391403111043590286479992213703827217709570121,3308045405389407639757883119693,4912455596463820727671933409359,24016036887874255834744861137049680,36348613611995263976402144514283602,24016036927774563482368996657109075,40242836246230734317731287641004117,38944762012251852897356984680978518,25962128096456232452716146101065816,40891873363220765053538114991790169,40242836246231324307301269463537754,30830520495764334128664042811562076,40242836260739172444787531461335134,40242806545342526317202417183529055,40242806545342526317239799772649569,38944762012252443247225932884711522,3248480404358008888690196355172,88431287059663199562113333663126607758584455469157,652583508372738039732870895018889753183289364921817191,19148842992262549350840910433327210,20528264743312024857251406316574829,11240795298959860601965833106436535297795266670,138253991962742876746046859520825104496,2337505251030925999026462627956,5345925186646383832476210606973275168523862885652562024565,3486192698523052831418128275575,289791500574969112473386972039515609208,289791500535351403996074101564446775418,180791640716103037802978328794078910588,337644682622696886934710375181049501827,25962128096455789640779783964760197,285803329829580036330057194135986018439,40242836260739172444772137492322444,186104251986539796595883853344057596046,289786957275600186021736869247859726481,40891873363221060201438898713958546,36997502145959059028320866741262483,157129178440825475785569305188822543174088672090261,30506011840789780536655439535544470,22717804196362452921557696723032217,196739374185451395950524763940745123994,30506011845625926572996116450416796,3169205089899388377286107469984,22717804237470210811408946257205414,22717804197571378741176723944249511,3723877189608053087101741963433,196739780467530425495439910442933426347,22717804197572706726601647890634924,312386754247302770771063868641799510193,4437078158896686718790319642804,3723869935610413561348873787578,329669314529122173022133540928552868027,186104252313358385261837534522327177406,25962752021862809743218582783793344,196739374353872896067342901056752883908,168093117060717443690197038956795666505882535041221,29856974723800339790473561267017927,353584951580955029456525739244800514251,29856974738307892383735677411694797,25962752089563983933305310782462158,186104251956814728986137381747525163217,37321961263987309521768161523144915,26611551472501694331934220267067604,32453885800303577860326058170489048,22717804197567836786166188569008345,37808808427581106160151766300727514,24989711416483701102559725712349406,3169280052597579692217973643489,36348613611995264102518327780743394,196739374185455022285189681470086093028,41216391921714895004714603023603941,1524566032273753859441949344028638220687594,22717804197571378561028340803213549,180789044280397931634582743388680100079,186104251976621769467129513554624125170,196739373680365814850197616675891976439,40242836246230733993472114470328568,22124680539817591831485038769703506774580435193,25962752079892577412450068075026682,25962752096817538760938691644266748,4555904683533627465186666748158,36997412994933269685059215350307073,1377018815095212671564847581162046186099149934054971650,212690516010925636152086164764332398851,29856974733472189105285956805892356,37322020685109933053746711951350024,20852535692034681337991861233948947,3307908780684068547398826662165,6204293319849893417429793817512894948761965077322581776665,227315350279731086245170045999448267035,50423787271391377138772981561719830635009862033827662496110876,4912455596463262281318677256477,285803329829580036329624637465257285918,63606787785857039964450,521068428945291364551727399,162184233775764140360870569237741705513,25962752021862366931282220647487787,196739373700178900107861774218004011310,196739374185451395507730837582561974575,22717804193947110417871014550149425,22717804196366732980586534314547506,24016036887872484803189796556544307,29857420400348812579478538015906101,30506011848043777960030392468412726,38863255992908636178899606033766711,28558900526089675608296528709916984,22068687851210498055109441380161850,30506001937269170889537466087020859,59463573735482985338868675372030200933186706224775349429082429,38944762012252443247195142530570559,487125595918429059119628072290806563644664601463162582816843372864,40891873363218994166107038874835265,253903156569515368651607413639461411138,38944762012252443193167342312888643,3723877189607710771739761482056,24016036908427175359814274518653257,196739374185475575499934724654927223115,4912455596463820795849171540301,137396854330707343281796321957309746716196748663118,233954513109758058639134019448673933647,137396854330707343444075411873551787808179012770129,40242806535669791036232736749164882,3486306342124979222029355456851,3724005335744968292979558848852,28558890615315806281448172446292310,253903155390880393487528392241174223191,28558900526089675536219128696707416,3724019843740301400874963179865,40891873363218994328232227413596506,3486192702655213573723934169435,28558900526093217473210867515955548,40891804034950016888066559675472221,957917871879315610108922875606253559101967573994183006,3169277634155644630609611987295,40242687687381390667784777257949536,212690516020814649356425727430185982305,134472424053356800120242967906435088059314096576867,27748455833809861944499745350949221,40242836246231324739686415571917159,116933333969643018812124374462030559290551485864299,40242806535669791468595893700565359,30506011840787713996911622384949616,30506011848043777960028201499236721,2983763960870122072414072681200101874047346,265862394982954168886372903193915431283,4912451970867007538901256018294,25962722349988821341376621411342711,3169277630613869768457377847673,265865153450081387399248813215248292220,4912447133983083493446827645310,34888101777375073651259213396515199,265862475835275876673440246468148992385,26611551471292030678585444024490370,22717804256813319127191388202572163,3723874771756197643273661880713,212690516010915964745421159140854602122,134471353617613855778234573207595544112895034136973,47489407342369670171249490091539455781509289518477279167197578408676039054,112696338947770438873454311403814242081032687626437259753429395,4753995645838190659735691205012,285803573386873259675482277098955413909,3486193907448872446047034546584,30506011848043777960030401059363225,3248491284690277327364642052507,38944762046103104066176495039060381,29856974723800339772459163562973598,29856964820279139865498066783345056,30506001937267399876005604162312609,180786691055414826935007816193742739874,13247339621989808726439422866417158648940108203,30506011848043777960023795399170476,2814900154965600207172963535608499517069741,1005799587227802531683960924766967008064160680210864562,136649415091,37321971167507623768772767603923381,36348613616830967290882857672153527,1436889230426796463632891239348912034877925350083238331,13536341642976962940886393892964284994364571905900707158464,366884615009421516494486259503613974978,36997581374122901314107782398745028,4516285765982884989921915050438,1652407377123336621595091204228402381448951977514473928,33752435438318754890904199749966282,4753995645838190642141626112459,133427141068,37321971152999628327417926403070415,4536115777825355249546074102224,37159692092101738334143883918809553,37808808427581106196180563319691730,484814970777868088527395283,19148456740462739592814643741039060,21905774902143333542426947486849493,23853123972658047252902510973786582,26773830558788354846927137632524759,4912437462133696564074226686424,24016036908433078317917861574875609,29856964834787578100638502636526042,4437086614293694133112160033243,25963197755239945819331059543710172,196739780467530425347865957849767320029,3169281252668745956693143198174,3644646608061449813135206029791,3644632100508784434046025898464,4437082994599965161911707769313,22717804197571378741172325897738722,22717804197571378561028340802918883,22717804158882210558498054978410980,22717804196366732980586530824526309,41216362206318249093302270859581926,25962752096817538851015081432750567,29856905399158139755075597758929384,3723877189607836879129082042857,30994037522091017821621812698257898,358910058667802558792632459763060447723,32453905642403350847595833983244780,5556114288125048972284382124525,5476944164676928099755417082350,5397684562711358952885683886575,32453905642403350847562831451167216,4991680133381109777699910097393,10437984803371554735417746909729934941390215666,25962752021863695313028312264907251,3723877189607998975727633209844,3723877189607836898917606005237,3723877190198438934259764468214,3723877190198438927662693784055,29856905399158139809178172284901880,196739374353835422318485967937972509177,4575714142308980675212971579898,29856826167363977514934133392185851,28558900526089675536219141582100988,265863855375866753692341680591165987325,265862475855098635551324661907005348350,35374988619123491063346348387080703]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1503081910650296082162259547023047751068421310007418460882542770389792762557681585510425430173845884421530290059372615846268129528956770302947899330508763944020612701153819136432292763168322705772774979493917398632910599260997420946644318091484712548013113360074845956149668034569942216400025061530685708622624479408221354493343914761646711518146144660209490186066112857295761830402704765424792044043515345400087714069431401604559686257544993112108097099015979332632050398742037271161874066580674654420304762438513234623094137166203762233898689865984019771305228557150526036607437655695664521279725783222556357933845851349093601772246435396664291140484705928452089975602483985371434552664946332535552718376173423402573234972224835058401051682533016791905309744741612138395152913550518202224512874147918797457353412577384995636862871579047139970009890193890692193210659902000756966078768545379060732236491389534144475390942518057290118902892661960017586735824683043273712454185300838175993662285032200416913644440360525467288985571587332125279150454134997168802230528174204812724033033807283836913141919247412726230353368537260349663078368780633411250210926480358836683065831257217873564878634626961082620573623996810987228761188540089516325858608371482114743939434826368203875375442833460563630887592574661442520816381074232130297947699172528996829843071400967959091144203140962787239539504368556443457186186876501899285818920590635130040164172649839308801744897610421250255440124236553527338864479687643114054925482592386600556122171660657693699102319462002212242792792825107767135780521397297021255204503111548036844677408706345466207518397669891709089033681019846760368959995444093119879724939329422002105899732680739850545081453702726058385585143750484703677782270545798402381970504755317606482910163053053639674701443903623236238326200560471709058605938634996998719102447736942319651493884947385387089648720115895238831807715337118097472211990131017908368915765315044786221591197364306088315852919254275451699123288744584809946506539159885812508402628482627050206859102418441475282030203669618978596583917559858940802029163226478905093215832184636948172616912828790865107088017030291860145173367058934790526201618681107628054418761017619082221929632794213852141565758460334423466337025374479735757952161568582337324206781283873026822604708259846588131157794857764560067624035974143560326883625922017671677473789448279583828493094713014393265366330758882972706020620020288931126009555030830968293751599894767100375820612115998227016869960532301473512439747519887980422589539129250915126833033949507113442975611725546940976303592405704129503166011597945954637033351298446045169726183475616570029642896539924131970207532573982353565207614588774479744467500821325360415391400408681822439658104976637793913669731185039792560318694844775767778639922032367033757836315956109765776457496481958626854586144200524454343174961137499779745864477444866344112599812529909728430876600636847628049661122092052372160043736628087420950129648072808203308206847039327001410772899518085187350901478399244397707193127403818821063138499976746659643810741207089657451281562191300198765606969046663361505230926610989586400937673420520754273466847353414015805870243908764489568104065134023624785110503950786815992957816272729302789937175375456323227315005873810348985793938145865011370042282864335324864892460153215836142335379890486547782433322159088995312717058036069226027729881363306338344685758581871893298750236084172475730962107434111299469224263758445284661373676272240685206913617024671969038635877593870919099063419847412185556883082794969210270656659364734044543759404517847311888790376200956568025132619963679548947681838066406770929489032892156848314689084883210913032546309213283060127082497136355405346954283192636569501554012876325197303094022870254020335274000491053051877535584770193345188094064099294479995306007981891850776660543665418313527561556808967729481457048104383793348822522064322787681177398798385688369456970007071500293677511156884671411526719030512143362113796760129910365974)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [186104251956814728986137381745914550784,14274088619341188819839401179447089757147404801,79661072799406498990828966677110565560937590921731,116933333969643018812124374463653944861820362955270,201698645310836109598556115135171973215076668250632,163706025371154781616953599482190788302644208736778,13756302622016330773350780332153775620204559397657137125899,26773830569670458164952863059581456,3644641772358171295239509678609,43812263020971992040116267060926994,3644632100508298036490177649171,91714892801540740355956259979051239862490114398740,2003795266946437167721850401438327643314709,2047372673828326108799360798565742073092631,5797046794722860128326353770934429125824163870228904842043767285881368,4753999269073820613670762748442,37159692092102476203906832300874268,212690516010896621932307325074059074077,13266664326477587247003565905933206922536175116118479444514,45515688268875829607345478678321704,3169280043742926342063968492074,24989711405600417246976269611571757,29856964820280024984954437039987247,36348613582981044467807019990555184,25962128096456084878763556424653361,30506011840789337598651277476895292,22433420661209552230975,37340191655671083145792,102823139908,36348465030176330114072247071152709,244591987919657472651088181227227224646,25962752021863399894898354881600071,4753995644657599039016400853583,35569376273392911096400,337644682622694464507413823329137171029,25962682755250377395092883033856598,30846685390612606851671,31436873228929464900184,359572319579343058409386526011871042137,42270324387911640448179327707257434,128627130882875571899969947753229799845334060898908,25532906195880575081053,212690516020814649356227553649929001568,40242806545342526425350395924060769,2177945404801116451703865372547618703940194,319035490642062546810317863971134741091,319035490681676629395759824617163299428,30846685513757909162597,35569088038618712873575,33208120996354283117160,33208120860014841272937,37340263730857307118186,33208120983160143583851,33207904660844448422508,35569592367010187680365,37340479798086304635502,35569087902279271029359,35569088025424573340272,33207904783989750733425,32322425044052719802997,32617500878443895167606,34683608285487542409847,4714346501600092891179362196088,25533122368662688864890,34979260527854463064701,29665913599521821661822,33798056470364287507071,33798272643146401290880,40242687689799241676373721484991105,2177940749988112413645503076523699211868804,265865153113343558693827989165887199877,319035490681676628510045789747369581190,265862394725460220944642957305797253772,319035490681676628362580013708703537809,38944732330706457668276424519817874,337644682622688421649203181259380595348,41216362206313673724240839773362837,265862394725460218729880615003106155158,366885183194182940403309992635133434519,265862394725460220944642825349101001368,40242836246231618824566134962494105,329669314529122175530332284175172344474,329669314529129426428918825336045148827,168167544658345684603431731556155759260,19148843016443869053687161038674589,303083537579696611559932339797715688094,1481023850501630978185743650274614725319327,265859879686828474043067178217822984865,329669314529122172874001137560996911780,37484250253795169637294854692772517,40242836246227044068126224663812774,319035490681676628509307166423131986601,303084186616814806974820963500683795115,276499951110654046887394198897457470124,2177944737672099768393121896163227806046893,2482865657495024521249288380165442782206638,233954513109760473243821999560589941424,175756099038706969950359742076466681280298733902513,2177967334548028111962961260883252571904690,41216362200270815513598770016787123,319034273459790959834652666715211143860,38944692706953794195363376463977141,36997412994931203487450418257697462,319035490681695972651595413098894826167,40242766921589124758391021220960953,38944732321035051453756143542737594,324351753429644611130101180045454383803,30506011840787713942824443169249980,372866709145504501331249870987651029695,28558900523675365833977211120032451,37484250235659953168592439360461508,4437010450491282843585693620934,329668097495384043224927410525336869575,40242806535669791468595893162777288,30830500683885788332490530710002377,30830500683885788332508126117272268,3169272794910591327533938547406,33752148201164298551842643976755920,957917871879315626062822910633974637382914666137918161,47488005329694070889270228585227670837490566946252032219883834981988178642,329668097554835392978500526735466339027,23853123972658047252902515537189588,40242687687381390649757184340433622,329669314529122168299154502512848509656,329669314529122171988503317254758832857,28558900526089675536219130575755995,29856974723800044570458016686971612,30506011848043777960028193713593053,36997413005813306805456352475454174,40242806535669791468611287131790047,25962742186043669650285107191519968,297766625527204497327623638917856631521,33752148195119669453769498103225058,32454083870705731396463146419362532,25962722369331634455210688206871269,63217439649027957153272419904682924933868079848169,40891873363220765539926882532465388,7258416758806454470210795742235712393761575604497223817966,2177940749988112413645503184742046965013232,40242766921583958967374465425054453,94768700150,25962742190879372856670636689332983,40242766921588976751985115715246841,212690516010915964745403122748622674682,40891873363220765341770689898257147,4991683760158784831759117425405,25962742118342052648240021454494463,957917871879315626729303276458142297520619491906820864,41216362206315444395499133776534274,38944762012251852897356972601285379,22717893406630182542721217735170820,359572319579343057671498748664979495685,138253991913213185178547718289151761159,11062487347334487942603347811156493484757687048,28558870808275177769400370908371721,757360023860510168089579859809052980194415648904420106,45434915210391619867114362443504395,156867321842132405853503949265734343437,17850580627670784019371763130014478,2337482280554747354984036801295,2337496788550026446072191752976,2337496787664582730534133275409,2337496788550134532463248644882,2337502833917084354158994758419,2387005926754846318955273493268,2337488326069397230059025701653,19148773691793109657040775889394454,20607184515562203670063239972426806653237173015,175400535984487510605502791084166538251583221242648,17850580620416196084015860346886937,2505848170378668872755913005850,20528027062451702244878707438754587,20527908220208668718135265504893724,167352464700290156594965065758757436942865790507805,19067644053388833872621995821734686,2337496788402452493482515340063,167352598515650383520173945803895060270851409156896,19554421889920217617165332783930145,19148773691802555110586853605612322,21410000446362891865177235560117581748768447267,13266170455844924885386896114501562305582447232994551372580,55659133831700681079921907376075357055643567377347376195804558699033893678,4922359109693563200872616729392,13462171238340134492622881656990468549127444458930342304564,766335835630845661470992131706669635581174260016192310,6277823168045917051855207402834006567785350116406576388923,38944762012252443229207136328719164,4763856844450421086705462909758,4922313169478949761892550810432,19148773691795766096273781121719106,1225153446653109083088467193679293788560198,1023690334131977337424957654909690617371466,22799092311653384577741966363106125,9456430744209033579670722186801563644849593171,370210768242090067262125696359370169174,40891873363220765215667701577128791,3054512117051066230817012878683162127473496,38944762012251705323402161348516698,7493878033849373048302736767693931019592309597,1520660311892185421788682554043998296819376446612544351,44218158821611262736342963207117665,162185288827504661027269398704780057443,18256278336133659118347871094152037,249905167909729173813321260888786508646,1154357429420146075486035416504971318565736,1481023850745009956058883831352976476478313,93546855033419252019039353671930781261170902440814,136925088326930760595301629074065333104,17850580627667980114272559278168947,146231956214627402597357637595424201589,304680891188065929563773815,1225144806103149778025903184647731802643322,337644682622659405658518898293504318331,141578441354150378592895681980552289150,679523733161448087159973858430406746885657076118592389,11419359154224326066785036818588634087145708425,1268718896567986644965181799329607226858378,1679253699004284626604915870267971656987377222189423502,5546274849882225553863759469455,337644682622678748471632732360299617168,77467080656571704037645522419373141120500007213974,1377612576646879635614740585275756271737752,1393942807270115928941530403698914733169562,160190878688643666460159782186052524956,1505488639208435419909559262113,43243523477422841977710371722763170,20446332821815833616573721490267044,19148654842305228796392688241449894,30506001937269170889530869017254823,18175237847540638669209475918535592,24989711411647997950219589423766443,1619383284520308848422215799363606720524253834961853356,398258307931727567176948364730504633402876630637808046195861986221,307070978079099702404504934646517701550,2337481070742475115146179615663,1679246391050132080079879364622315950503486706030320560,19472896056278242406129368826420147,132937404577323368204012283503846136757,120974352615259122691546873347147602871,1306833842785742463093503094183702638992314,330327761951383371345658819254193527740,20121933163596276451316398278876093,4463144892267073285137925789926160090047296138579181575104,5051644133874994990240136027133720056542716850098651012036,54885720307371285201019159149284549200728815683470764440916216162254625746,186104251986542214742670987780149222361,186104251986539796595883853342446984154,204720584246881338859006714030102191067,21410109355331121188374347072800045407043951580,1524566032192604377716725484127992072641501,181456984672699597064248273477489138657,42270324398794924303762783808035810,2941563158437869562961677032420,204721233283988656893051901059554647013,1225157434742744629909119313592613794847722,30506011845625926320794537317669867,1225149459374769920413881890732658852994028,24978228573137909871859982460410722200188460015,38944762012252443229196140943809520,150885228102207156482906656400770440178,93547345628035547641811796743501810342506040761333,1393964076459769102956566077935074203507703,170160007765086287672575442036093197305,159524723336574566287133852779850341373,2945617771465679970269035036040815633341438,186104252313358385113849235373769890815]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 604960577233743377652158364861225057425497182538332545545813458570751505445662712182088609493554218087324651228725605476790398517552594986187887905461359251457254684511947036795499659248415477846290138257614003172860763431587060595807445101551615697304446529803466036342035908326630743341684432723831928108395458543287257814721910453085884929475612176127660197215310620728980867216192801870870562687221073221048210301432534901493877374416500384451680959177139470785659099956340850220101375286098872941062866911574255247203095211229119154627894712491590215178802654114852444249905093400147531233466627475951914344680722976350873696917085490665386866093084839268008136144007241217900343185673472568556189178355615544784391261093455414952257127290709273423274074397519141776370405708294529451878866496094797798206359978031817515290211204474801254453742569048050208096959936309467604487141237067027693121127715930882265473260180755850047413233141809437765014581468271803250479937594032369384867869534161812663792040272492721636359940477828021948428398930770987527908557764666138087842854327369693743286938855805253088902468892486790002889035644750253897259787737037667858846098509643947895893067648796595294840877665956796568180558445966695237117610606012884244526322918331859257413672814453201711047491122930730293537469776420125372821935605902653902224785642492576438623296350525545014673174179751085841463410919368549766410539338358564735197453716408808911491064476679303583034482453997603909562746938792180434679490233330507015152626838684525747534626749529664725208658291111481423011912482681399679960367432071023118445110938642043513906634639870057479866034685814622442397643038662650977168633368487459556393318435288951560646482826028193237047148939460526429785000303580612393275422247076044497471508253540128411241147304735939585902282343053267703803636520191203751943372402370231067013144447226131547661411401321151630111012860348140291665033315623971423682346387797131872099116866901744057876209682137994449981859708523972948563111376666300531873679681222687594650062019993065614198770431654071996043881744094690182558227024140371756683265740590180873859979337506399837711486030596028369721517897016648496085459823801579858412915243063251833521222000269243464959624799638817239218607025575752482921801062654376390648631660893254103851889136948238176203061814779701332952485865337259325046046742835206658454228390809775974576335746699086432559882866912393981357831478468789753409369049016640056313501493037106478619939889245454403111230789293672054941707232778491226005325071011423923950596914042367496245315439696681605987211524058080768119689060198061492957642772970393669718368028220109281565252709431919372693469875844660407048795813896600078748758290581679336003265931956149508562810497072479909796949733407031252416518895130415003941521632185491343047282898341475032636560339823467637829549845520997749831628971051510100700602020780841015949322548445841949718690299804407042641989124144142290393334097845436315224985059811468145143067480438673132007496749207868389391058965660124148780482578992381248128707143453274166058965203117361422946925391132696847272985253533431749944412600472111987745096883567127712993994650110694621313107912211830817590944441709015959057755556012504528685096592121974897129438141171940769200312983477267579662349687473378973991113332484052277820380969840745459519083837166266720217893044140834578930825661153072613171662294110431380919626535272892070061907941329005118993524332437232618760807967049976164504458392889462507444462327864756936211612037250680552646500744922761300777797284048469451054920408502972415008471377948695901661874830460836437762365567794811951113335238733728712345897582495993254481319221836612766005033248270370571778178402165931598281429159260976716107644685507963965652876250318309024548045781659362813705954954869212816989263896947585648435331150583721564672373331093613828348394703639187576467926446799565395293401482682924490025640978492525435227045148229848720936479644448601059926512462609558833117643651637097664502)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [337644682622694465540305390667305688064,18256278336133068678422324312644610,1393961418003945892970163009980745885785092,1393961418003945913521901943429441855790091,337644682622694466278175153615687752720,1487686276389514534842249716874403010519696007903157279,1393950783611883977854961485662001073593377,319035490404370806155455227527166532642,30506011848044368562052540487343140,175391615838862574185930956338293479766306453036070,168165597626245850748294194696632769576,5001541331993214099486094761002,362232479233911775702926762193090878507,1370956871143668409307373025279332562708721239010679861,2858456298256038507907365901228752038337592,30506011848043777617684252483951673,10036516940631206325216962810600213824529800250,38944762012251409959220845788896315,51427927413587528830988414364906824581005163807710365033798721,19554154459808751045490203254070357,156866997591025784887606959978268171350,9456496089059172862883842097022919493389163610,238730696710380494731008416262845944274548990973130369387029283799706868229801753073785961,111694650957116006356741573428511924901310845115220704864345196,202063083947292425474191993834082590116234738113647,1154357432746461229925643386358221603642480,38944762012252443265240331392654449,30506001942105612037758934926007414,96422560514633731438163769458496299876984469618703693676911736,319035490681695972651577398700385344635,38944454997077333360948881503820924,159524073863648278552254083650690784381,96427464742804239175820840601036162520590284139710027225570437,30506011848043777960028189687061638,40891873363218994148061854039776391,329669314529122175530638528949833538696,11419359170176684787235695711145118614606683276,13536437413716194360324283851785842944853955752043125251218,1393950783611646293367418692644816489651350,1393950783611755228463360477502167948303512,5476950207682244258469408513202,69180182190716853482256714016636866615399028890003477735707938465502994060584883087164406530264571117,1393950783611824577284814720853102765382895,1393950783611626486326790126560417566792944,3060325610301572770359120305419,359574185808670222253657781273946070285,50624065979798600865027561077848959294703986432373165860166975,4152318912337411259466817559874091747638557574683507306629940652547393,1393950783611943398976847183928390371089731,22068687926168473952010093023468902,367552312408992277908090785393162165661,319700104471595153943091194796018605471,338309296412583976163744493639943429572,8444846458827740903588552396098314956175931263730565120950837307772012309098713504370720730815944,1583442398240398504550888891588719260814452773706014159,67342073884717039171419161760859997865714110994419630332433915687140864580875771147358536316433100705222839344636,186104251976636276576748716322606816765,1436883393340556095841543141780397090365236629708840447]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 104272246422242163558009963457067543982911290708416353141071369655330046520257538531186849527922704582480914135035110324447572092121829850021951408647553653822798127449894663099218328799654725607021016852445053955837928734106908403621207820072156582946292869846959323254636836544338919713706162557441624602678523962485034407635330622174097082048898189054238285273957114543085799479653361619134576347137328147781697369296286006898435832751049159485927565339585883984023904919727804145867870165080741027842181521015916254491652003873721037122861019996648159959247277731123863610324148551879205515619143587417187514610859733609930995278238667256208334355627717985782722670534384225551521517652865497927185736058368791684503782014409499003694331141676567656633439213332949768946223854040292949852895543550853904365773997096786219944126357704380525978832516065881206544815991264570236660195411379514412406314352986584573494577082079509053409023981422086244397814966611816702965800215691115135932569219113768807602564322380004131789151009581683452299712494178481385239932678642334341434697807738748811936762354620374048482399229797345442022898572536669308499413307123976997339024024954900918669969010481961129092706392077358628735722829408208920371824951604389148687364229570866793288606518899932608018789118279808576395528975017828380721123121927562052376920648999749128618134215921825209126106480116668920974421679472664446974813484440446436831066685954324968069399224100400312616666170938992885185635608304682521876290058722651915918921611605903361501222893443285165314252350819143618058327997565967179968234825264083408568534703302431232433791370342603521362802713540994061518560825371469667638878482745532255684771941230201015360869550192440983312060884878868823626849585036275191189295660386127945256661650646003888995069671752692433495381995602481902217965064391934243638064595855087291017776868655278510884528518927163224785720621735504055683576790083082325065804927741495265573506820898132860504420449298095355101695620652700564679757897061460243303500396708549794174015635320231757482126193899444675074352732194049829148721836091137726134417514601788518665024561039668301752744253843820395782892030200718413089919843035957936185395242888537104180938283082331084660653116127165363711991717524089644411196738610408899075837117657552211108759548236364537050221977638181190750703457132249458575827035410963297293964991811307390675840788335980983129299650779113258762816218515084034577617977120726037701151275220003979971187160779138322610166027633321296716582982444627906535366632440434901754603419087155460576146124328401823956413177054414955129712636729098652729231888423063190891169031170612041170173237765105092044228636903883572805601232069568283604713631941826249882170321620205081912771959591410252038716022477839730975663087451653438445570127303281059371058773228353815887329901352188836087671226457663282594000050059644455646121015985132648826374165673669554710044378809156692471061920257740658047315329386030359974718742603630212355628935055366535536710)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [20122250090754181502035651380157953,2783106833409340887774589132291,394954843183395291245635415146337298606906106959647577651735174706,3383769531297149444101844797914165827647860997462157516653944704704067,6277823170604035631597923543973270124524035808443786436164,618761141087736486368738587014712371043508676747940921193240567372,1393942807270294192307187498458505038896718,30505982130228099601588701602029158,22717804193944601282332836420132457,1393942807270353613429073196716099317112502,1393961417030271395795740603273219605634744,246083038693337486762017701800895165793825973221699464945586893851330299043594,170157979098273340065056150185992363873,551666569932150302788377878448313539640742162272942540245520257807685849311786945946059055900466780600259609278652295,405300584579955423587663509274602059757788291145131507599624101978089925648272,231609910894787383103025454376185064431380700441345207116649744096189468647314,616655778060912474394547854866258172600514007599030213,1003475098084167229703354265702664820338995918548399661964683423775956130431423036801526303730182205317092,30506001942105612037725949577175013,227085898877571024424766481847389036069750779872707434512552410448907573764075,335650840421014144417936879519382740973,1393964076459937483353647823101156454408175,507544491279521633956293801433404848517188103857422669425789436214706524758005,517877265961866745506845057892636422704668413509804023,418008579973595056125381184246063863930835416779260274117733097465,101031145088925253662933898919120314364,12187745566283783607028747213652359231141601010474059145215]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 22318076715151792214049972644256635938238896183305011014611403509511724226764553781172769549004560254506961844343606036646915545673498145201482408750049951067985612933734147266608384430065290833043950198808134845209203908654796423638199246435803212132032108023304838783527295982598239937219800829045933175083199095205307214844859781543464589455169396485134187451560983265587722813802198683871583596786241383453348810468101829277307360491708649233021860510098413977654675848188410975730261338152413055287468493876881807500683026431336393982904237467425800926139310025215921758980421693207887652230416428144983088561907531423709551410248457436136092450007313677191560220493588472199365478802096294966879499168296014775928256015291980489878909108320984001119191173205381202792718324624521127983423861870522805241315461387588988994750755615340284322242806168210020983901986045931613450834093380585524305245380231385648079597554882098820037530749830538103165849138161094355923473828449602562890967644110743461902963676248117986971715935918491359867317266910115340445825077390713358818315133271238916964039753395888173231037501582980877139792082772596837722395798454127325165597481304930322749015635129538943393725124417946740858748115609532463845384902431504567631816697860996943844545321990904780454521114755073663797576896871836294267225080768122939910980974198134274196011523451672489352073588804130009192039497698038225098674450863139514876634943289744663383210304666162338115249418431614094209841811010356206263313348884355008308354229925500071249242123992537898300071176641044496228175163413284519181552394242753634028409896521167586027246460602432092190784749148122291022349708406338394357717737846346339517469733375247247253381329910719322512589641920438343149540672099145376019110928375514668091240020748146121489204738149914669028868831849027294977973430840348285914956107999713762306364850783168898210895172849671047537020877290614110656808840464764500695787031549084407026722243684900566738081004796086193214752847694723438183575661831902868184623578418721369803920081686734582292211838276552913813745492958447218575758665216298097711324685500299303693087857808332847545741539186829589943190875060999173283929310281115573234035429896316554086380471447002763737275427119135113814283924923202612844687901056046852143090350801056602432157633682896484557591833860600391289594563616697544489244278580402703502221683760157978784059580262334351824761568200717950841991671883196185981394319906058153915193913645530651045049353389240935913017176744260499636231152145251156979498432803420942661243209275926229343994140974730865498601984015470449232373599864910484332824179595514867580105534900293534033796493381134692695131749018568689389331975531347540406647186884495565033389541695875352025332992709413224050436817083100284812513609744946296212247371306875861531951142038720996386853752538670)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1524566032192485535472954087621601756717116,170160737486172396063055233063922016442,285802113053397515004530094914728829138,8478221253777267287612793945530241760099583407796671080115544943526872858086002336368745909428435,149555026204089692279617155246125064405,307070978108810263347354061244096684246,5517618569135780617404483031624379206737138666373141602526,140914395283478253091671488996003586274,1393961417435949322606314791787679911092473,149554458247109230876720594081467179258,8220472483816002326434459567703562174965481077342793469151844138938677017781909648215492228724588210385166730,1393956100523966182942823176541846603669900,11419206691770613081462167525221415474873082255,30506001937267399659799836700090770,49475169103331233299765574116571209987173216719073292616259894439070769571,2003697564956783609333285316249412535099812,418008579973595056125381184246063863930835416779260274117733097894,737237469214935164075399525198234936137478095601294753813584519606,8220472482994915498784471025041434339131475862398000485240522301368114585291770836571968543916678582630457855]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 22811443948520658667901859025522104151304471063882963823418016601429366112719764937297558713395422219851595156554693655303300198532932617777538120134241382928177848653766868423178191536003025298519043319975545228679957382917792910779957281977522085273044355939900992361709053286629358510276547025718391278585937387178287197548296093714568361758770286094012815235601998518007766643838036563365160988233227373827841286915461580457959362549939564161827624312359154370277988593457972872731227614963788551311115929340302800193958150820477724772329883303908418789045672928077391323201516411704444469211057810801760737584724666391595226272216695368722480839925407978712347596557401882494684096788867657771800828898117955516799599387749908320703631097203853980127975296106166962675262693243288210964272027949386389689654317151065750472104185606413339078925486420475893598975990718533994764926705780249821606756533346213340671318706305506172249418685062849738326259691388355976432909520579218524726752753634860057654431246950045291988535290630628242420540551493588036400901335298164080995740762924027954389737401012759871402443524439822585823116895064580238050954428868677137718663715198724552131341766216379189830657792404264493285911266498496006318846327138087400091056623413051124544739483599178143555875655142051494748382578874859043125591931084838263622103398968803752751696239896384199115682674629161764579591148406500792963141101002886690685737579914625288920454742163809581438150865690212295634907242889116066510240865319335298462201859459221268843422103916448893173512160402190036316765445241304369474860141586885143590894123296110993892693559860076242530864099554909049921822729547359600010841291076760919080349589505667635022583938576995667058771638868861664751641617088074914714075529104461178930469918621741365202768626643469477062762448688246584066126033984139226378209051471069538983741990813631155979444118676921854125743906075381577588304869754833314700057860690268752750990391589576833597543557317398265990356626814753508961997208057215938800285259348189724106398983337224322882546767610665989460667786099383792140354589736199974863749609190641679586988109096357587426893241572053600793479532496342331939753107442107397815665818862862053788586831464061841908858522234955569852361674573392125857497577904144417919010137717445894610625751181802835018442237969327190906285261245893559124612238975133403712153892279268456635326397681598732386069137863333122392704763254465631794063678172776755099696279611694577162651619930865893191440963025505302097438785811400886919152083949397627894731329860136003422654925547595229867618313000608798233284817037082351510523766141685200380643362493306719566288522340608316339800974424545469416982955350015937947667592495105095600415549848008365244702562810103440583022998354050643116632913189129406670672)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [37930559479656249827962,36348544258338844324355649970381447,37930559479656249565862,30506001942105612037756732144657094,37970849813664483375029323817427656,149555431802770205566461018002747400921,4753999269073784573876480516831,38944762041267400769710189517480672,227315350279694818322863526147483542242,319034922496894649172777626191346115299,170155788528709076630406241710032659172,1229767792306791221400536031399200505303916861617682595422795343532288251638668122361925724129641183683324,364228999129560476854984011798878462718,1034939117892495664712679640058809801800883671593775240274530974281198662332751737876325180161,289791500822561956476607513468725764866,40242806535670381890522439967318787,14274088619341188988257275404322167112843436809,5068878101143102457537901542926031765679973464042204574014398760788771,126335341539595003712899724428257030276113849225861770261022207312808538447161609288786725,1377628529005738787540071811617385811125035,50021464246120340026734893918545456389522822193365324617327408,1372102919464150566638032043971118906254130,6204287327326511208685888205002497110212502564025745908537,30506001937269171051664865461281595,373573328625332811714045287390868956961311831508973699273402721093,25962742176372263093368073793872710,92083792000854686139650860399780453961891224003402,185622127300194846322980714695288696353679643091789,11240697265729331804156599170597656279598539599,1355834505812867742546922933721295384847188,1267729188228734577747379725141,2941500292524812669686589694807,3179184780067605682467221545817,1747827161026191124114523580505920534782812,305886569966500165568832349,39025822326019093788656047695176544,766335836255375443310293401360292633074156694531580769,1393956765705960642133549950447943930094435,886073374391403111043590276566798869478312111552111461,921570136329459195251736637572583845868996356291939652935067738985,21410000446362810735540029879471673371051795307,19473420942854898704821981739754350,30506011848043778176200983613023087,116933333969643020759621937333248803050410658538352,14274088619341189057571037271926930844622037873,1350395301040884157621834176290902642303861,212690516020836410021160769756261557110,1305097952986920271863353293975010547155828300413772663,1236055111683270488197654453512067244204921,9411632335020900025727687879402364,330333928368538962083078478170904175487,329669314529122175530314269776662864768,19554471368832030211571950102782851,319035247173919140918604195990038225796,8478221253774535276088804908926708864953191983140383290550592809631249164869388012374540509356934,8478221264221176535629780933762649035712076668644093938414548368458084581803285070690168806155144,421299991877261128153023158143499495862321292256184230043512841104,388386084032281579677873940892158556379466326490668712815772672916,6470803559777660307767524055521265432573955217200858037577371584406424,319035247015451933343945585107155919771,2613613838774337763069360065053523897328541,3308045405387804292319843394462,760339657780783627020976555209252712450159829667193770,11770239292735098172728945991197003846673093949913727345588,146526869075342633080952147067429276016369205289914,2177940751367316266693816665352112299320251,21409940550683245781172361810811812132835304381,11240670043142655615148938080450976320584164287,16815458853089688723569809985718076696085144516,12993132388686382321796384035467195151313648074104861496367805935539109847283777676231,7293415970952355767294051039823568622133937296382381840787418670277579,20121418122510461482176662851822540,204621425485473173642898786000565763412912027313101,414702304457088702994131512104785846987969170867557645467234378703,167499442076042259561582549499671782352,1132574708316795968929658889488231364568018,1372156094831578270035895752566157026534355,227315350190570389049341913923781960660,26043871829302539854562700788278230,11230884683488960243400685106617654502927825256423061300183,25962722379003040868005932969010136,126335341539640235218681355423222323630149104544562834131240793855771039834030747238376409,116933333969643020840979403864519125260626003796954,159517501897453097896885473851262936027,960849642111876956743274823395493083360022721825907688,1154320875163365297010624036938659954205676,30506011848043778176238358954288110,673533403548472718080841923317103129172443521842947062,15421794621538114650717938894436318802508435613349955338286229718722050760990081000439,154208703670512698482867703334604907514,51428123552045670440191035763118607882084881500592505077998591]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1241010749198510980935267473368281798861545570666078319711661198328438341405256623020328839190212882973881075970508268023354229122248796776636639817419840850008814439748348775330562749220647305337018358066547082589163688941817869484662306637080371425414055279973067403215403156543618337786580568010001103749494178809651710030995172186454187865442859380849095697730570383312895283441927721046119745330412242715474619877648317994510541019403764397746993712472447224707664323010450441997551143168711471540810113436582297989465846867284514466061458544288331938857324940897576128191045103133199101854344014237778349180370342096347456499914753575889965474762315209098508239329815317193214073609197240057307301185826608409934218310250101640629448897325731028198834911910120640028545981984393846956430040079762820293941043506023755306408494394491728574304717567648793303976875742150522424546745271922280029091345348867178933696941090212525799003677982292118986794438432264078059942514083029002757703307491980913763549611596563926858706845053949330677633714261718773942546459404272321103623218034087627078135069918742399401146954524559812931182043392699696789848045392031106745868011115803669491705800604057062767235599233269120502498099511535880579992122050485520033061391228228485017207303339607569324868552016380792375383507986102129448796060565717245054389721267482661353083441623243231019532418380042779674305887757074054977460029192711031032542874192554941072288391851715204089145168738510034434958215247285746972409865183489085477268424810172792619252020589625217812713485083762355575619338774936779548965274464396428436847349721150416954488086762754021661758994495927886206935229986055915525190799344385839657426986656394523801490925966627677700029007066863484345693928557950690234597341344823224963656432802373835847213301493392394593450824311367440739108595166296255921348103268611515147197403415459023613451687328357828155909941864773553263234679356911720048987059023902407883341762443816653640496604501789509264019014221784887958675588061374783618991306291416813404253642848246845329612971946568316598617038108323202136015586531460698756322202508239164259167008197576881731420887591556579637021791225477314374270357016156092789779697708523171931370854080031139951220220529562134383492341029354610601262394413825445611809083396973736746116082211978713167771552539930029510930894262988531099894341309726586339876944567196847727174159663438502563733198948504981932671220500240877315324263539564178014005729979797577444730125535613670674308720079192045676084342237063028552098542534045520500451249168141052153218712611875279206866101056421024554185307753013765283230288713526193276730654503060941381369344399777000200044333299487658022612903209543934456825943257157755869073958389837351579901435719637519856234835668465134251031934509923029283738359766060743626754009115235992834015843455938169523707988891173765528091901306679184024572689703312532029563460644883951025559515701512761870647479250232048252292006751156805423035956979050247062092720378964945097342970443743597051807797927049064853105200356439981940277720391874904723378780123867534473281764172700453955517419876991734558005809928081589219707561414719469874)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1393950783611576965097703382742582474417156,340167534936708154257348307765596885190658345532269320729885578743378535359497,167496358505978722265632027459172967435,960880333690895068525998188634619938303023873807655948,1225162750762222459611466916202882492113933,1393964742453248214738399575522564147422223,1619384015360330498656049496585461994685447135212184593,126335341539640235218681355423222323630149104544562834131240793855771039834030747238376469,164843743828624522414027886624747856920,11463895315060291163429726699741428762838410267,37930559327922571191325,3723874771756359772853804770337,11240517564073024765144612861852879645299450916,15421794621538114650717938894436318797758376864276220251572618315993604846199957988396,28272694240519776354527525678990191252290952956388730526702389288050926656,85141436216108161470453413581068330545047111509060,304683694895006758135669830,6277859091391188464404209551385939965498973396360602625097,281709381361361985115268171,1838033891344310216053666244285466382296492698059679353193713413703106569177703502,2989201166607607103988350965054294104187983,159524722504614782244198385374002422865,51428221631775268211658338086600043237995243527874086420718677,93546453560108005466929032448054717223269059634262,29142405036985636400213564703241163381830701555748025081776125585679502529969166853217,53008863186806842994620814786770212887919912447112989161262718881674863722,30507170559920549075961097220826223,421299991607496999186516226744834549449802880638881693308748932222,146232362140139805980761949803211498634,45200061518314945841189718868206227827927369664641706192643223,238730696702944466640930800892177674994903592923796430468532017824119526897319162386326715,112696338998654079923379406835579455436964390149068430231741706,18905305500027971459281644912682275,1955681866176353013081424492061828052234123314495513783364213216005659791854342361738451101001,1225158100005700395479864765523309837788521,212695952221593251947708497679944263051,116927847735839804942300833786461509709467293951392,2765983245878511705034564538047157202691493,1075147476646562605622478860046471203671860003779060534727972153197611532742910632555558295487002691773909,72151925790217345968204569161733669687131153661094963500969532446083277189097325924343651343055138264303079532001,231611899015688489875482639729581504783208662744191635094467866546664433526259,28272963851509800895074745407023693437855537002521987649679866523026040316,4128249477881501487008451757735925519457574117870135875680155995674268614114420223]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1038355263091069239213766969991289875965988780468596144077197982248715630537007929788580714654108956182870616673812039851880074782859049540932829728821286942502449585169677403195792685620498928801752203422607354826149388786623790486946881033068293726230314451216715574663890334424616149294394901306382230139746152937141682102607616043865035580839411321243195769482314060476757063661873710108346611012617814141803118632696507894316971433292220429323030014743099727643423103743688996373761595096272409798121238224792397552378518746860350496049851699819987146236673457499696300207884848043024344799484753849684668863287251134325877536106241023384439266914546278340270053615368924977282585779805741648124279248925946380301162681680897309036176203499971629093547473984556218298937764568647686352510171646403885993112871618906696829384329010529289697560663668403674824939584485752922953343067863582455931748795756693096819011551111056515383070776893816588354843831014558370828503623832225857465158303913282709458884826841955156918448356313124392387378877557920565237604097520691408764852213219712036991722359630014629529716787851437638752890588705152106209254645621407867558832422151364702820307762498573295895043310112374389165155234945662451286516028257301501811663903165444349103903143233191248548500657730223288289136671048158184122606926220519342825196573294182282016114883171718407441784731231218365245947322465971035054247439182428687058924218931477761739056545811875479082620241751724542448611199114345538065987175286035308493479265501165943281986475828719143710845888130818936958357625041080111046981986380002256938799432541138727630119628592882118166857519127791120735822516993696480077154356026406008840996699865458518048417547102970634130888581664808007058379652646930651292012135224377242133034280826163068227884648730880219033687344527015673785182884617790234180118541864226027573819467299966977996346917048318291092988390182916013504918478459839303975711157791732249651906313883577991780480901077377610725613674943786900621488661089652169949786706525786719122708640720554874921633296393796418698422405193925085706881858178099454287126729653732820351023555565689235338672465593106735443473597463552439263729083024277706885272623502845433635933458200460473994223359498612983623893471366612014800522923423669396970942265701701231178238610756520913236896975762540483119187376144657404243420723738833894627030711306456085050653070929373016359323734269699255947200783965808884707420068033454137535720660825281317669774992340010575151956291747885727994655904955401042572911617742027569291763890735047242570115992984621528094647764333029532506761052751984977828418754241068332224520477147533030293705201569136692583217350364647627034795678611045067281093134901928798491020147288949634016475643439514741307557027248083351515486624615225160059178348615979773737140678996490009381035632928622265121827302242521635167474186974754406948126990221)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [23059662072136977555857764647288069954489886240,8807608128688607490461910557154671075371808945685372840050527432678562755176558086355277591830396828914296410,72151925790217072561863971284211065449446190220815572851283955096438775848972182244295087909677586790930190968414,1238086334658776081172139714143,1043087261798070779303000135295988670750147626527447645630553608920611796929836387449963128443,53008863186806039501063783918656205065109360211727238754720575556311164548,27941653058689664312945673729969880561059914063908521896973582338844272337,83085918475211065061209952383052818277,7563015470566901302037904264077732322508498997177543103237028867221358,11419359154222703137200339343394245258229950322,51427731233197440354790848313021304849165555681327938605262713,218945482863198685049659918305444986652905408127023944910144064164375938312059,6277859085909085475202971494220708675343123604847255463811,131250264024367762880982887959987197889106325158395357657518074661808200043243407773033904845558917008,310727143599617568053798802,3141164567892833768802069126679769005518583306550642026720180473800605,2709759344680411471931192768322760404082838579145789001837387498760131,50360533885162512166576479966237747522932505834176879415040744559936645069,6780123521726681992211096407092907360054257625,7493747369409863612952449321318152696262076379,13631047040879003451315761043482588,127827493551934893246919025479497551672605015649905719079242888082182303490339687167535069,1399390646506503898248580027377782833031138,310727142806975237542127588,700482399175885653210298252422379993181732085902190566,11240517564073024765144607106108407688890984424,227315350279702071877889293716518905835,16020937708524718350793095716863344219761453564126298960708796987594469048790510540861327410309102,15421794621538114650717938894436318802508435613349955338286229718722050760990081001455,18905196561305104749817564356683760,304686055790143162203973617,181602194801900411973984258903775483073151973828595,19472896004294431820426746929129460,15421794621538114650717938894436318797758376864276220251572618315993604846199957989365,766338759258639204778948300533679445051936180267493370,11240517593316608688813128459157977131987281917,6204215482827774427179942870739681731567055707390358431742,20447135089180201046003890123089919]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 41418972311266185533779793741716541116903132370250857690528955778349715575311665400307215802718744743975701942170725502853392674867733487600388328845493397893447332208681119456292743167472530805806840672929061798043888273163190984915950566721651893227774457847927732970960378250494268768257850517804833736203233405940108606369097228367794339584653759687283367464178490395061973357879619941876644729429875537151211528752607821362268292232092240456860519521792747415557655304438071812321540419505635285369574870412713092761292673984755496055133816610296957076644904060094496134846319891298882541291145336372626185006148105603494355148405406587753833682272596401705681203019753714786800995879489560584986908113217792501651767079611819961911242948725826220729555720840311626787391902470817099040739604985584501945483792049489415833973406022049262725052118137696589807189490860533736036573254438499533026846464334982722759555104896608349099889218275856089628328334281178475098094494277447350132860561267243449037613658618802474317820242508328184086899566945805661283061313412026088617243911292632877568715814124827641369164332262062834283626193094450446244371962959590383525140270821360321296832586910369681126033723797381496815216175965879819471351386811082503061913673521806226487387287855143025092917525812344145751846281148388372330617437297108441362543352681777701416347389700950989655752252943113470628082282250665390279798613881781762231519361364589659681455118984643488119016593635979499980282129174358757677422902313866243698092656659420969919113209507578276387356502396205471769005215121408749976013208638657805400366530772271017112209264330535847780964704236842677107157584392616588699140249632582399648824362374237502301656749813003402823911995776875509127053325126739439124605865200869283635967365548254352183679139217480599399144032942081523801339170151018148486482603992782558112057014542013251114134371014934011997382320017728284073027392908846337904334273007265815858878986607833393876884447350076791068099306245128759562992786774258538962428494157891359608333918158393568848167959647580597272650095504002147237404519000482084390943867648996492016955997719175383222752452102272440312308039454216035380554787079804888274557154009803686019861264101015454287798133608281077627510775936179630747031143420933125096432304374660259562921707981788089376288640441251698841128648320186645780420715144500761502805778022621906190066995965754822544665389312301551596576298485531810395855894000450076429464016025201882051682761437859598986257406381069335608687428336998016420933249737966643809788877636034454165009509039412633308730436412328497906389745183611100898162986302284417120921426572894655419832514496040351095344092856059701011530900075140083231252586334988192671008395177580784196200373304571051071779590202555771091198054758919736138330871794456315439454503868385735357637176873745157587256)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [754342751187411048128304532858212525555540392636098565,1904777179809503620735858886554166420722436709016226857520701628131014677262084112,11240882379340263109865393526187938018289821716,2371650883614038955248558956820412251222160349548249906507392507359104881131628608,1393964076459699774683456567123281388873951,167497332061711025497335213353482365187,12873923434207370923425086677047763833776506463918190340359,1268713578357651950984488909809001106811147,16020937708524718350793094722984902106324113010410898264669777114728930720957157424748903830497604,1075147476746760331226419561642464652418214957062348052882359066372042251004484299770822107569850048162175,1075147476746760331226419561642464652418214957062348091794840294117255467986043652508882106456962874059222,39665940690084459236939731544537027001743907673040407796609942115043461447885889924697115277565493974806972239696833366043135]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 17883991699880740995687066077815105603796902616672926575914125474939540707327526425887235955657316708703042585194285397717301780810186887976668360503134225103894225755069120686361837603291914392784411528254450820944333663928318643874170742630485234059163033012096410096732510574554641935550990917749718705914430460545691832183677850396804597215513326112927114656238801921818777310699764511311752280108524012110233001782932341180162634250802933892387577374643057927508131971048452668553012723002240298951494970882456810034968751748223636035814154843184980658793890233903151050659373313199515316235564464596869519276302605153969854966591361915484770071683954041185896543188593974227572071423285125168192859682368752220175353796809153480419528174146434694631726448061992704344807622837733682229552142615224375386170059206672674183228300144139032870491536036083282783205191673899944981612939407965889124860290810541601596190186288642791634854028543342946550408149632833397726121566751596740375002500966896960825612891496217683739033279276726027619754528722832657925267449897721792206350836369321973694608422308547807331663280975976807483547880514636925613262074569753757148665061200531418464301900844867548621489269776355807104550730387493687140610251714135225511262604516455990250391132644789438259949610412101474605884587400557200325436489410207655906212497361036104760711627804892979581348938660390221669858842842139646633801710267774194017662068426292481457331215060157950981681812208978582162481658011553563685493050246627027992016489037670036523162594401638307062244182950056303458226262080478701657932703707412600984803671471596456852970632633366342827679532289525699971221047412473393972092193012908419532011626871313365463478010207855236466725439335571756298975395154033138419819565759129182295969712790441356683337648792325018979723972538560330178326224647907521232621165435482908978831208463496211392140869596086266941144098142102126599147228232718481723032335721500670855903618982071634367403235280096985534566110081526595396490267286224865334504750556378397103890643603501020795225892471581309722307183735999826084083397939213020659606890522527318026240996269050191713323966175075522664631425851986623926758340147031132920851853441585243269342792094372996871711903349253694793707729116082650841115536714904017428421335689927672782541653930347418182748084879190336322270040977321132563220858158032411012035980549426594824796930109578392439542086185961712571846046226549689806380426378928867588505847543627319788502286219122461903681294183492125867601160337379047765561319458118647162368762545990016781987679056124816994366473035520371495410568901331923393030160465636056113615851575727717191625834709736116432624780355695950266278692004312178139904325785937874412227385954290681546290876250844964853136076384684729033243359591035141524952)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [709460768663289475738041495536285934441391732812261991,126335341539640238089834803864898291483043546875303963252570320102875321364114827804519021,568963797081648128136068744276549900467453858190620285997322240758529800606091121317931960841047371786865,15421794621538114650717938894436318802508435613349955338286229718722050760990081002099,1377617894613785801479872467228290512956073,4660951427333366295547412949069555283893760457115362628358077991884939151193382541740372096866467361807510211,8478221256761328360042997153602660277516294079382467093072196042577143165047218506942635667729237,4763827823146768212953573993392,69453588535388801925553773833625113229199998764273766942149909505437822828196135472232875682382850996,4660951427333366295544926333050543422132834034431071411863856580528163990301744670508649402999253090657479667,20991069220408646552827260471696554815296547012709539858785020580774133289282702494380111838916882638893233920375193486863359]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 683390527751519061216561830341528235388330312576562113864033928395807413648517305430446117944107514899280252337192105668161856429154323848558670374687371802104578095289077128766131509839786842400285447642719774087666147882484323265717327254873026141509406911820794807893066699072783050877457880034235037348570046118738496512065389819670898937305858616308665992902166662209021053175870140426476105552810900161951516701227502387001552873573053437103007418956905474264154759763058362998269748609666549924665833365428302417105342993788325691453935632158031323821431791222757921206235369348091340133846524441236742485391873390949645864440959845144714356509460687033981604975768001264705709057020354810064499287460388481781090863668302168994395499147888833471514207231019624384667538615282826143164421073075126166359755573582125133231182508984157272905890132476351854605791593301706260563512048497048626471512647408649477599438246627643196805832698153621573445149607159576265837130710856998108042100120702537544696178258523535827625253457595072651483712383368086555236483755284244862306311558978031665313863243127842230904414022535070440955836361858158738629435103961327522345775023149493965099843113953923012693816498254162352229459288386698777708237170124695464331284521465585926678314223740862548964186741994753961339053222724082723912604631033208972274860559764651031403643943713129214955454324609126104556599907762518668211195981346646918541770527409823908302981377826006720927922436485391286538318117059198447256857871817639202773282736234762353334046580822303412867647111601646152004722311110427161374354913884265845290401319912712120159386444876403895658821459155535577570866019479397219119163400022198878925011529314794358947395389933987658609096486589209598952005094963317014197959498120936483466318177036417730428339827310979735375209030151223140492061324717263878571347832771372271667336265957223610086976448258577421299843889583719897032695534928915577769024709288343808099978299316022348344880348908351577916058220097867101363111042310134622075152689987315477464755876174016159934714386678639845344524111928071921308358714876208422079776737956480119710814994290374190112183882596838354806666880918972847646741690558237299290511035094870046958253204504048838258095246951345936538619057201061319111066420734185451208695184130569961715119227758010488967090798638414634780964652780682937055751262787797392794576652081147717511855244996310246672005947379070624301081195476413610261061149881656883021649385667951052466289477733879813717123187229392873333620721204905396679830833882270303181111984253561673666645087564136684376551706135716886386535870875897175113383642474508154579624723992328720619006703293369586137564681181048940829396198744571107556813020865569434439502882383882689703504199622879656)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [69453588510943374834529233171915111426457409415995482648122549004650822074657851591707358418796915817,146525977127231042538583808618966706179886974872691,622647204156911426622259796502209390886190977064119445,1034939118256998090825561175976887240907750742112117565070959435329053426751701694969645477033,591068576128544781727751297693829772604416480118598028578238679499636734823742889345041718299377716654884759179209908,1075146929833856964441678085903911469425733661814233628500808246935152914650367924794668165607374190652794,164835955413048496683162562555430841746,2499167305821762278881357267500279601409486,1034939117892732834957926352542351158105941747837349742220882724296120324747919002438469791219,126335341539640235218681355423222323630149104544562834131240793855771039834030747238378996,789893615735831631609020841952694294805073740225423380958862224895]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 440613713054432473660027876120502487783406128558225381670208302197568285288057001657506291166992986580020789813659781186993619188047630732753575859189540002712877453510113510097911849216084400782087521495410060470061386222665064530895818258974742423843457531186082289583360049837584313563951297392634960262253276020702750828823605025036303898159555353694790831002333155266086830411345703865241715416275475884708666132036816201054024164051954042546276633026899091194476420368446223220456328761398029794256062392841928274974782551209977567123930593975980577234130285169886226993481444833838488751892643581829700391766066636194383702547770893331267989362821255876991569442501974438330728884066136619641875271751383801579429820120550700309780574320134635285153887517752838549648075849752137188592555110453934118239331089179640308290960582850160412889899441140635875554710856427242216362580188655354137621925369223187916264465997352457675873131993678460952155763170745757065951581657835165748036299868405595442697596867942853405623068061149022011471970786190697144537325646166810284140639698578835957057131147611778390189829598952086343792337816075277691359558785978043304642606993587300680593507011330535291676162095790842852586797953032332089847816356753632061386132921630870649336708278875106915337783572450552134735607637933017409750494930498812279242325414491755461096780867005582531753629342039621972449278932685307022507721873524362817958078779016095722681327967781276783836590295271378334716404344730003563627776165424172110970213140579210518897148055255649456340314805264461241395514725841945309064213276482329640847437581597926764780710525584175585016391991114069184071335177447895679929371008231016943449110919796803769445347186309834725992364006542585127728806663572985073098102324988745276158170538968673273703639088908431625279934185202202980475405724523308548051723285807570038685791671284307295798735294827193763465141703006375326226973273479542477668070369818405664027633831439967077658439583267012381381998923457667764970021335161470013327707687057822723749500685509816649042340088754769895828985869927833123104435596543235806222202362248957624857015473929556187308704462702358212796171929917612566265736995682309625744669673377927691729785883792461970062309322791805564149057209505927711769865586413633011706262178856552037378716362294098506579124060680741154326755516517017132092357522920873888575478747036840718216049968873349038765025107504772643182760296868968735043236292628703436723675818646999668976949011369182486818603064442535781949914255190693698600392138032530069161555688943555349048457458554742359864983661029532916649543288252534576544552833060369978201726066778874412945151732920547874788550066587611984087849182664047580421882005225350101375188980770799325850352374965358856282598508)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1285033838635283183003101181569273394376266,15421794621538115001200537581164324262022031814964447971299945444325767832084831907767,136925088099204199456487437825173630905,18174940631905824673532203854999483,1219699622968864713286370020710029536014279,418008579532230352217707879034919294430270741980764712596305719240,137396854330707343444075411870747594452198918991850,312791155337399227003144128595268146456900964596245436035790381359925077444892855301340325557604921341695407924817913,2337482271403306670638255157243,2562385144523974467609756701517621807017636256733032874034294905254153223025872230648936441347239717961609438856139091967]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 42916603282819403981742173674905629587988755018892586539098121261611170596629192162060004093978450514655002571474403057619276546811558345341100410547304584474149964084661610477930813505951405379025415603585811903114120390015147529197328519208031990986844157555689375857436925063150178524513365250301378427665372729186077513057737482102936546427257581217278657645920687514977419816959067659251900568947787819919267564768726325758791715085024388233989219653592163912945213881851833414668300409407146067737127776269331661347129160010771864278634625198319668892794392496502178378315564975040460936173347872685983650727832886068235530596624924033684789283319253620361911721550956311892499195743276619754982998467740404818997076946240829672070123891190107012146216517625732941443874731864456561152744098238066982528924138460780454932646368596378967031046671515511245105898085124977509801267827115409653586598691700061426500631627871156906170980208340595575106835964109362181236973605509929575299588430626754197729174714270836483313766130652418103062278523802109669254323030021647468990217692051575056835517916283825899698343485444348370820545447499776623947621449853070338948723031700812547657788915699283492820323417765864044844443787249600715671013358052488583694901031751955759074788358489612109082126939128388495938582393671119301983492503096171293341868526988585497468070813589035768638321900654070998524701126388502980487985902772412444053175042852245946961909319260155318031610539776179203621639171033498495266844143462011779323455410372072679474042799193391704007463988652418003426690704368968232644251754377678048543448514969893327995068085561045357248104298419493755286061318729341393151985674378504327758527926753985605829593533005386833608824020837152865542222863278252961731220656688159900433619103741885688882428949118075087051093852039931742282654069205977988872982657002823263316596699561729010575007021229509771205142965501569772664255682692381319031839576619351227958746428351870119223614979146458527911586840762153128927413953479911150887718524133874544538322267773263565405370654191204782836971274506222528360044059023008393565403240738020258772116589102871603245057454858712345657968967835371077999312612694570715869240594430865812407796561333297098340449011386100980051414686462892119397864891814078093543664453040188681633026071962375122547746494232287283976165566794076606145516251471213508719231175836622791697079341573368192022266067569623397294269279845898088277182790787574731370584931110896513213830497922053922884503932629928291631745043796302902844832101850239423730712461390634755177830248828737666783887747190501616074889474439937231018902353806435464972680747535327873479608652743454583794174082274984608901399603474681208275544464982106426296898300230325630733463648943398311754854756230404362933978718891319829119256669346939104881939780647456762012541)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [28558900518836120726619945607933980,329669071140176703842412333810634567710,6155076841893647969334734224033593882969097171486417989673,1643332182081767934966475096620591174376589892134744170,41216391921710319635653171937390765,128622671163998638201199328809140575070896821743977,8478221253775810152549328043710384539951925615730568755223079439044539781520315794971079997501804,2416733410593332912086616519023,25963197755236404044468907309576561,40242836246230733380850596904022387,40242687682541997445961574196556148,11195665625187754118371030811754408379378938230,28558890620151509451813688401572215,3486190284213278512100539937144,36348613582981044467807019185254777,3486190284213278512113425330554,38944732321035051363560970254922107,10794834846150292915297037800674564365531328892,13756302622016330773350780332252819285828127122053290013053,108163253709888075078563266182470565121862392131966,85508105368150104151647735891403807691071281017215,22433420678802275152256,50421972644017510345706665352022409247471780593867722512773514,418008579973595056125381184246063863930835416779260274117733101964,70985485415340860617101,2060145019191591904061881332110,2060145019929749903983484875151,28337225423931683942801,3486192702064917745769821254037,40242806535669791468540917581394332,25962742186043669560208717403042205,1377625206665916067359056995667181249966494,37484279964356260222626800415060384,36348465030176330186134239155106211,38944762046103104174287089580913060,36348613582981044413735236354486694,11329992833241945787864406443752662893928755623,4753995642296361760984998621608,3486192702064917745756935860650,70713464310026627131724868700361604713253978062567338316083630,6848642674542264720215608776814825189409528169913987433224071331557818,2505862676750634485357627421116,3100769087363605781317044851488531118552063755264700993634175084507582,11240795298959860601965833549194421863843475903,22068687872975442687037827812209090,3486193907448908474843516645828,2177956700724061832635977922208422576009670,19148902452073750031044638491128264,11196291815866810011968004041531986138970042825,28558870808275177769406969051886026,22717804196364962093129069918532044,1137487099211262991619707323668681674467907830341546447,160189256095881422646269905353879171537,28558900526089675518200334020030931,14274088619341189047667516957643888645429047764,4912451969686253803995791798741,25962742118342347886217193354473943,212690516020836410021160787351937495512,3248480403915251002112605729243,38944732330706457938608985564262879,16950308711590272831140363584301844052973498849,20528027020131770701370207555400163,36348613544294680118145767288320484,652578758135544901425318677609042378970193707840156133,8921354427547468002462916984370281288921887207,244591987919657472651088181234744340968,156865780468090684512390237427472118249,22068687848796336359231651895095786,25963197756447100751516811624722924,116933333969643020678492298917018735798749965332976,4912455596463658589289255055858,1484751216127785373920747068845963134423286490103034357,5392568618129755697076021183550598388882579964065295339749735771255290,2700641055006645235189246708636377554596348,26611551471292030678585439728972285,265862394982954168886102676221156930046,70713464310026627131817434144389461492513009875622038107271679]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1354706636796668571873390773851739983381374107610820655794535315072141771883449375188044071049256119634735748176099409798821751551253496990817626144425799791843876298369016456775767672714713497846539903539266511528383042202859028469065182272847384285938522524802594590737294848601087564534236055412473032296075859018687746447465292958722637318951628376684465618627054073411937593631133837525703964138922942626705468066030478135683731661149016810820993473507583554568930786260265593196430844938786929236269017397167713604549226828352727290456097536197292012222979491342682408772716712073766311652573568933015362649282065907308480450519479088964535068443276891553215827127951952685792105437113533430543052852705057825060671606202945902488529861722349501447836640230254296117576124541368099981204013994877303661940524897361413449972087379512000561525708268401209303765809464018728364018669870153345917987601986210954962560529250863481852241070768159100498049667885143817099753534821561569262181656986645626007210440772590307372207399435663102238820899035751666825478484080971683428696548581873192230759905986678856059837587601575249418946982716681514937899066318337696300363938908294683749254392921626486682862727606918609121575537330515619391032246943484602474064046549157675988682787365396774772217226285899541622801677521196365538334446759541167253946355240675950196248779155099975945861873489347911674210566239055049075862498200557591692002003134058222828593610902885573670683996257474761552345141282351494813914661367222225714908787004237244942562288427331204860497300461129323888980243664307866885056644116871972209872052696577613767003429086239860841587586635471411376103903282522833553913508272111724173840185442940583936440199311467023154755912935688777974818079194797802716847496024198425695521038931559375335039564454432717567556186223741799359692753185990803960380016249111768913055152308961673310880016958968615647820347181295218818483071701874233486072022388461309471697660160474542007842631218462149785578443130003060470574908860884501317749803122503838209619635005590716642369723795083508986929417506591085645553540190975369643445719350989426704506325773157162121548537717093448441282120205817907276593241139353887239113670481179844355552085425339865863751392530251452441276437770754993117913639128066467897084001555083436255692213745221054521934940283574404097221288890191774192075710150771218453429981720315026880583897476487237851608676342932050558919415758791039027301753229292188596459267442130629429818477955466499596559933229008912832325827317836896188883329461622495226008757326775313034788181355408094248299734708410413822546988464017381234611150661897804864112909628353256728991733224684117778182515253396096419610489137926832431740796115223713312696081073056494604457118017600967110761498787987609857257832647122066335156880409814014919045551075305739380991006736548856217292812105928687335026717189125525712877458347074434756711365396713745719275885977995555658036778727824639912831794375377772183581321819972766510989666315636129718188169572742053282108693890179947355679293068341072139466176302566886037781775594836416309258240751637273048617191433685075870860286465219765703802619060)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3308021213146746176319655457284,112691631100516811390105610326378909613065896205696038297154061,28558900526089675608296528441422350,30506001937267399659755852475970066,3723877190198438901274415641108,38944613459446990122823533520859675,37930847710032398234140,29856974733472189105285956805898782,22717804208451710937560003375280673,28558890586300848794970707833958947,114991852444682696101605551659280511525,13630898439708843570754343867626022,13630809298354608466457516122059303,13630977667871357835091935800898088,111663589682979597731729806091509871146,13630809283846317967368470204559915,111664969055216670494908551016491889198,28485177951590149632565,186104252313359591973633507150405055033,41216322548708135246497876854551099,35569592367023072588352,111663589851363623361983411909969949252,289791906470754029510015992413751489099,18255882127613418893479757279244877,34978143527394735665745,36750328120520745792082,33208120787447073845843,30506001937267399876005604162712148,126335341539611287196372026374366430883896932567599516635074581821435383585540983627035221,1034939117892554950262369145960740300287100294888985443752817314336491672548866674190805217878,2346725458793921752337625438934867020100207,3486192700884326144845229863538,1679236159914102877606296427276954150971231876464259699,79660492936467883474770346387822556013440562475638,46205059995704975445822549633510874483399471541541471915717248,4991683760158766779976407331459,337644682583045319678876023686871757444,111663589851351534103787265616612209285,41216322563213474194442350834070151,37930991930773590356617,37484279964357293240301525219717770,38944692687609210104026253889221259,337644682454299560315707180920108331660,28558900489820129916229593095516813,160190229770418496934323093732741198478,126335341539640237206411271475706126691394796503844705338828371665065842303311727158211216,37930847780401142411921,2535534550886862549680078303894,2535534551182082512453469057688,2535534550148938741340634198683,20771653644046964233586358163714716,2466267937864200616824158139037,20771653644047997377359677001151134,20771415959560749822319662706832033,1911600680795654940527782638242,19554471383341354358905655729435300,20771415959560306866274713054327461,20771099040863849787360533543498406,30506001942105611911585577055335086,4575714140095263176828780524207,40891804018022546079762975434584753,28558890620151509451813686522524342,28558900523671823842946676698165946,28558900526089675482175947128746683,28052080914661630323650256445882893739034859572909299191889117846473650882,27894738026043368125123,38944454999495332574027354762490564,36159455849409736716997,431060048281340003435027335067329630413488736492958416,751366040181198355249445651310438463997031452672373459,1030068882744613087672879592150,18256080245175486950287340747731671,37930991895589218267864,1030072509964793883887432643289,33208120996367168025306,41216391910833382162625612026065627,37045007525994258084572,41216273064960471637612154258567902,10385851542738602906417452183827168,41216243335055682440810580035613409,413068652465683404802341196886737935416797089748729770946830381794,364228836791055485127356282627592663779,20771099043281406044466639954096868,337644682533533763769576553964515209957,337644682583064668247518231704147440358,37044431065241954661095,14036685339096487350910137165001448,2765985239882804286623818176166197327409898,165504545208948177475436322175811433195,10385237520852339718804429211284204,1030072509817219931297756230381,37045439871558485652206,1267729188228734577747379729137,1257898205234695997158389822194,114988526297878425411871698757716914932,1238057314683000550357629252341,8438344098112162747599562595742455,319035490404367171112593846004146090745,2386981745434548960166161265402,1198443233426012505543415476989,38944613459446695713587870778897150,14036685310082267680159035093005055,114988526218650261864391506063652401921,114988607486937960871035792641359459075,1257825667914451535548186735364,10884075935245223430729421172554856847270064901,41216391873348564340362195088552710,10304662483201372620683320763200263,337644682454305604944805254065981862665,2228529045707235120633845756682,942013257174427361569105368076658053526283,942013257093297723154498686380869048382220,38944692687609210086011855379739405,9991937232294204471963973874873670310354858766,10304107873974219282118315428328207,114988607486937960871179936418616685328,10304662483202110526468468020720401,2069031779243344498142536712199611286663954,14036695228109691816591184771003155,7716972602108294948081653238958193228483146516,8438344098112162747564376612680469,319035490404365962186774231374971384598,8438324291071239033574798873867031,334985658634503497718475150456691208984,1851285632130309276821524684123872390918937,38944454992240596794496287590953754,7716972602109025501088857538793952302015460123,1652313475330600960702426500729174214061234527316587293,319035490642062548138573614836771042078,2983745349243806586122407365125111840092959,86378756148799635201419131508463724270895444861961676188300065,11794708332266468339195066903483098213768103249620865921828,1951119243186930360582760837925,13631284714477801017453615199597350,9817805439059803696941851830956840,7716972602108295027333994860072778745585972014,10304662483201372620676722619691824,10385831774387733035052035771839281,10304662530355678051965987264770867,2466267937864038469641897095988,2466248595050924635571075265333,10036277337309508370996634897422416371295466295,2228525420406020251993724531512,10304424798713829827670540131349305,1257825667914451500360324920123,319035490404365970009328704911640736572,2060145019929479681378708108094,16876678292701649848690133898375999,2060145019929515718971820094273,1426200023318577680278092362562,2060145017715870166034166559555,2386957563523289040529119523652,1393934830279627669643348809082270298682183,2060145017715870166034166362952,16877015030530797631132329203741513,1426202437480633859230027494220,19554293098212818487381336563135310,16308800550079037912151171608884047,942013258472501593130725300958664130671440,18255911872029598272850107732341585,1426224202425265783218413089618,137589296963945671945693783565447836499,1426200023318937977042495976277,1366712239546580363954373175856447019922263,18256080235503637004795047330722648,16795825970994305341248740518277977,16876708003262297532086269615027034,158859622352872861802435217420427211611,19553986086660648848836117639213918,3724005336630466009922844537695,6155190601164376991564922722807249567916256227334805893988,7063902636181436488782819342169141151870724908879958849754171529769829,1132597306490917369377124113785454716269415,41216391910833381586024113912787816,20771574415885778080750279213036394,1505509191833118855313507332973,1733325222779563420268831978350,10142403264406796920968889223459696,14199400206876739002634748776002418,11683460267736217798799774760448885,170160738040769533662959641604422939513,751366040181198355249445651310438463997038049742140282,244591987909763624186192000229035127676,20771574470293638699949872411947901,2535592586410618537686426301310,2535592586705838500459817055103,2387036154918914060811007275904,2535592586704703454788411044738,2535592582129947014878112363396,20771574467875787366965415567274885,20203666998973540595094892531266438,19554580369215722666703167251133319,2535592585819259739250352567176,2466267939044846263118873605001,2387028897083324850227645100938,9321347339181199526631239275883760010841717805563738324580561075523629118727920094286271522536102371168203659,2535592585377042346230762025868,1312283014090218242402393209221014054515597,1312285672059610266876510682030313216521102,170160738001194142165819378025284350863,20203666998969998495977972689384336,20771574463039050170118827137414033,20203666998972507253171997188404114,19554293119973778622510648705790867,20771574463035508359166318118286228,2466267939044485913588917711765,19554540717655698586675468476986262,20203667001391391351618618278917015,2387028899739619906485035316120,19554540746671098885137655751357337,19554540746672131920820181995729818,2387028897231223062003377091483,20203666994134294659068690996769692,2466267944062630871569598624669,170161387127462157100508743357990286238,20771574454573913101669821623939999,20203666985671666329799298587931552,20771574467872245267848495725392801,20771574467872097117430748182852514,164837902494640539059783265785561789348,91719353402539904773927235133904746115200155497382,38944762012251852897356971795592103,2387028892360922129653771645864,2535592586410618467291375449001,720780414356115682753760423650793365893505184777759558254027453355,1287150714129507307827915792908396617028699909729661868,923230103500860143901008988888897334812510116872561195874096100272,10544335656992455400539318451132689690107815263508743336884,2050240292607766218680700515254,11683450402905071752510227998159803,1225154774826340323530076837660871300232125,364228835949253840413778244883976926142,137396854967778408279302638266682218100653605008320,19553986086659762324131323880911809,2535592577407544294304238908354,835966738881975034780854945757838125728197327197384240863963100108,20771574467876229782585015058150349,93546854973506954994915663637617016742925465826261,18255901968509283989812306585859030,299840464750482204119577560,26861486056367815701466,112692047990190126392552233794576603898303398803578997537518558,1317078979283322084131064585714763044646626681984496608,1034939117892362270416074623401059714402622960559644806336956774953945567157188329930672419809,2109658992509538397338682897378,30845568350569387111396,14199400225018742864237818748089318,11115879665784835340019556634178535,19554580369218378997889363845166058,38875138132831876710425859262585063812815272807025570998413752697493140463,8631721346824383962305297638138914623973039109567657817075,20203666998969850345560225146844148,3222102007585494634755712837696710368484203028617061158784209607308278,5665069926916418109239344656289562263256937465,10304702164988674225718245280297979,1399401277085353976518551128707573930898430,1916641115850338178804156031858476629734399]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 5722183625006119393703427274840729436709365522216110668398944172299672228920623518927431320120593853602772809739744681802785921195480113906909749548876976958665516780273779770580528804156945576768185577957740335825848068665404306772403361760803722844631786753424358287945793168079739442933714659448690807950962829699128700674984221519217975739843619939761063635463552819903592900638740856732472880547526203499203053209945539898084608240369033206392680518618245474420136881199613949628416634103191406987421392486595203159455377776387652842481271894287639695370198210849708551166559801785831476145774767221650215734186431554784092183787803124861885989022608027692034833121340096177946321684692629850334713888547441188087612852612673330984138806663822044644742178719477442698168657491330860338874699493731907287566882109954501116490868111888952308435259089766832124377464044091005470354056154420552346583363937147602728879745361924045078137079635691547319277965484720328430446361023267549913838671063577725117711229612745431416147924937244369373877124536567284696833033925623496740313638746823607385601273152439509802721194034868626869575939144413394511340395007043068790851188275855747824472851969839530720616271910229626675668765986224386402887444299039046768658346300853528759615266014089762706671206706835039719477051708123448495928640846228603026845783707903594707774307600660157603124614356993750849753709955556471775175591160706756851074678318899182646676345928566858033387866667379600222009184923378071078961319350736981957529044155358002843554674295392687661648033844440814264260170445206671701162389988283967241014617493491536413146295781509615175178617692668769536767338428818048181808820409987105286417723777712178632492645697294762609771887628838077758283552729594238361314108107399617632266912671023886796225527498227073871205244717165604422731401970354645272140757074084206663155782523391565632382364350948492317778454165022665557111384686575842506101895431317904371971067374444342071040346947142088365556462138445725460473808126023357882852679567865199152429492720253612916667059131092251404764733347258012113609006987657687581817943568233862810172051342177692092258343588123612650672592827723733515392869062235089506594674577256307077313146543475601715349599787562811082608225755466995505879831841095999473839443448064496144222730529628338511120194111768742361764819050199192170299652849458165843857423529244031172635274364552060755566549445172265430905998359131523071128774657008811237941673310980498799547533695108161511940765674622149540728500413188587828841421502783888747289682018967090934218141842959239398255109874913441937852368116229805952268710092233404152846737508805417833708595757523433097228286165454623949805903462406117129823416376970489187946955690900676658673927642465449609474181890832876552873779246187557443111781306950826295099813515183198838890532069811144782916307504923485325018553461476338112418068189818677640045999573337628387973826964022415440776234928978100587641761425272028356979557167189940759643590792168998680235998900175542906190382335408942032484423215055093114557010600151523661606591651753014414942086771751941058485659756466313303123236504432982721131117489628494052342084046129689993655018970435884532047419646239272288339614719908672626000660779025167101146404561633850399422557991540967627290603694786699933967427019222577464216702407112612610120745936872370632379552003534346690785957528274667440665772555820906174295905733069445008694172937076035525916671446808770964273628635195173155584254670255017974542285205472448345290409632313936092897947343453119377302968103122767904207149755355031525558296722189710875102411036701800213814133625506663318785067768325547315064506219043675154345060682062526779900358545053048067552722189725621137150254251006783144190366276323890431873006092602597081499602791284249400599340506116878716817478214317763061604484316028688700971571573467417691364043335550852117536613501796911494299022822180529821774628611217810913481835383600702659152400055060376499102243079702257289322814294875253315815196683150770936462744288714375245478904642043026605950716169658367986140705667688953241705910508906110612047324801879893615994833546561503640089892023853464951189404057912606186737668131214648983063714340470627999688373967661634105237002395138260231840059192601626910491749020192786202)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3383858400998878452143338140030958353793373124101365168050108763845761,340176148248709579858197550683812039905555845857094232790920963166317511816449,1034939119167727885580119550270169010300915644884248806356755768393307208088102864280052937986,19554293119973778622556841079059767,1505452361840152808872506144230,35569520432560378328551,8478221264222026838672339355813224532385101004797402847340270261273456624644758603587583534544362,26615735832783831647836589891935972843469175122439660119082605977966589438,1366734174323727694463388084826743790745087]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 3389218637313069247497196837293751385909464969372239160407084043726771619291938978484272748847821066546804425074664403489118643499100827865958799321682522196112802964635931473279906208768800344865448351839159024160084175860692035527861011392180161644656779082993656369989574391144540731728947695980293089417730401792121973846543764255859114095515824936268526154810647031767075238579442020721708962989233480462190134623995150001726120810540016544101233055456875153738029358060346503038874239477199976393839738369298120619197459003839282680701922542579722224199918844827569584738286400622363491740155721284453256477984275772412083272429713645350603100857824261633567704406330843190838052167789105412330361074366530172173888356090295455527033726291083916938606244901186621372345227362949897089234815038271891344496451070814551033655325834781800483178874999423706312367660619149478839632915915414776564722194361651352903271407284810582338137613265409773912731620418432224521072750154821301322694242301720269281439951845438707592139793446041081520840577489436791241535646203209956103013403320633717329334724122470111648290608252575266352183822825362619197026112109929613748174196548011684797567276212447820860970510525661213140966770240020730322649321054340326801080319385687860676768988419606783675164304392946397564390497292654206589433078531174202102105212372297763772199233586674371654932049886859671759727320406898707831636880795405928575512071059624670756474203767425442350182586808080408952808601309758269692441766882033440223165168511391609520524229320347544456163782558222677645075958978802308315595825206317009146346925457648539352426683847003030608069743621522561114515182297547989737914672245839254244404559659638472516149901232123886797157452750895341648021895198999963153729394872594356990509306448378011001323602585253378167124187279461128059838144038296674514025852841353695028624944728528212366397840108832846440406225039745457727178630548655344863472348225578326867111714834138555699118047350117538623788288657329652116508404461894158256614647542856630679542358708406373142466671142312380920323815453826699433451458862901963751308920152042700258805994148402072818187370330880276190108809039458482793909102083066249822391241417537301951903163643743520918401545202389825156285933115705594816134829538799515344752443258781240282126825147433540955732105592511622671206527760163061134952410081149617173341440819410355370983322124637283424158325316179055259569758525979193576315364057446981980282144156079971563837599109628898471271803406339159206519738839540165800014135098735294022287118436955552598900930090799796515741736915346514916258929755057294059180034561235819357696647930041091086576014098347581562047003599032615727975582030935726042726494534676527031366705558119094959451021045795045421026561245334825641388955569537210429657973470603435909918376168510707131382163441532)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3249057021555451169033568735804834094452495257885356307339242132485661,1733325219237788558116598068768,218041188476811804355618179920843934865989649281214969791079850322723636524587,11419293808709735243075065967052432927390971445,126335341695279282907742946882861707354492044780765880526432003304148815903606610241631848,19554540746667261926233761047492226,19554580369218378853730168192218757,160191122315273628791132846360252495495,9321347339181433207251296991319292077417091125870785553842443636986276797551427381659919684019407764374795918,126335341695279282907068915303480030152145557478707864139254489807343353552095999426672271,170160738001186884773942685214421137040,15421794634203095509575307085056039480866804253151808285042884884129245608210858096449,10304662530352136132988642660038467,17363644250171410975505425225267089,15421794634203095266932495066930593195271209650542103259874075234196142257170429360070,20203666998965127942986967846336455,8311306525876419660767264646881495104397795079840203275946242750422561386676928796414670029830122,1312285672627656365718573270990320038426603,15421794634203095927454480425890956298205538101956083726418623433508119065316816959468,6277823168044088205623354718833991364256913825747486488565,573444107586114384746567635045646243429050605936460932817569073363901007040018692854587142099423289522175]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 34667637650229276515767286140994799232904677394960549315452094981163481880429074045270041140627564100090782667916613096465406919554714051474062681639859315294646117373780299728937156118785349433825061302040648912747160364631066655550660882104520330512872348512335269296630894468950789757308829307621838891345201755235215694427085818318585914643495746201217952006125784367971233790706126677980814160084369734671620730749634554518244493109531480638732697417821063908471286011267047962481842748722918347365498225676962977178436651231335147696057392559802960773448724780678607066062245368837724229019973137025625858407602218116480589337555735055547221715853535765841454366094405751275975144576401278190833736889013507943699206676522481172338515225743588396466787096254523571687034858954674723141329629192665061795323484868237409221362391171762942254923432530889731693328532283882418018031745522856115051575086124070373755150495199879851314454496013897375548200124436274468900579214842093066908645302206039758008278237035117657061655047326496505215794903927976058434481570262554852161247685582357840357951856049356614387853999613465058109657715031792469932004464185858266383809309594654242186773055945307358446786836283055204801125712166497567451782112864436382337022491477848354353850237103162977236275323268479588570779132283466462931876184759428824762399666389599426869085407116084812943844984688487083028806405691165428137508297245116031257559054028462814763610392185763839746499564154876594785704219916359139576471768205107585121517420884458492464252588606325259454803531492531767394375177083285502190863356090996344086925880806797869387200462758668326858599396663915247652785119019701750642119593146334725112560515654133840210346537032633811385979972274708273250726785693728734811244204374114050968000162456417214215474017664618392434764528670921899595610885924716647878745667390479956513361230101318741388507807872902467873937978038301820545995882056738773729734805365985004881276987014175121896396435154388654230363790846018588631133627266689789942894527397244815086754775191000653514400027620229572995706407086191677440429940953124055377331255333448431310310618752002440091947142479059583160771167643664022949815960458278813453824994868614625347720685816650445958927440161315226064549502334878679237905455778787485039531686117368312383382117166721473950082985460379980037518079693055490893631871276267613185491414622836243785165562628428548690636458576076492261661683115356283315102914054683715120651805616199705379074616365627809015986431201467627256699478143275499468624894126001611379739033482588652374238671065079125489762468097615038093487196168582575667139612427964479141919817971036595840120473430941619769747429910647452776177807756429457863852758018897021109871472059612319147189179026821223159881378703902502613002355158796474056710477764600)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1882543290307995027701720589224925927157130084294690339309873043534698521125042234,1198462582880386551709876926523,2386981746467566628293896157245,36601619232219684714558,24989711416483700958435737248315455,149555026223918496524505253017593329730,1393956763758512602914436763404457285793863,10750184340468047047859177008174673371253454929,20122051956274826554981376516077651,36750256177261958510677,299837365283146665667082327,33207904660844985301081,303082807254493336109248948334871820382,14280529863433349509904810734270559,35569087750545592662112,19554580369210999795603806972655714,319035490642062547105465769151024445539,15421794621538114650717938894436318797758376864276220251572649748212813055914070358116,116321486494753588722697696041310468198,8653603923711965991974300147193336065864349799,170160738001155452405773418623985629290,20203666998969997919512796838082667,334985658634503497718150761527189813356,20203666998972506676706821337102445,38944692687609209239255948248856686,38944613459446694974918353094293618,2387020429880184928405155330164,751366040181198361230971632342559891938062422556391542,11196210130151411992129318538610008848088021111,19554154448928418254548197777717371,8311306525876419660754598672332923478369016400981230019184297354721894731089482020148098888218749,1312285672627339450649925839864251699279998,3249066894582034894670644175117601848082512827575029637254436335663232,1219683668500951906665607317131034897266997,28558890615315806191373968258939191,186104251956794173704960667946208835949,1045462423033795472990251325340319287458158,15578148468979770443927650657155440,33060024428309432023451,20771653644046964179514571306416543,165507141842698307357653609988424841655,126335341539601336313703194513822217755365903803772065422248336701144515667410352074766780,126335341539601336313703194513822217755365903803772065422248524868030487045212136741648830,126335341539601336313703194513822217755365903803772065422248406025786715648705746425723377,12549958775154089399339400140254745989367069849896889231649108981338526221492902490431210307828210,1034939117892488260351569255292388258445322367622250541290673599364950319714246820486879230463]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 32569008675426211147293679827873736467702730972190719676771568940646014888614005043864810193257683890652760314681127515757529155511441772476340209004112429695021973459350219399378493601573447856371487678903356319360082004316844075032550433754688196964535815984943257714584149002057452972822995677296320110634007983862389480352540152264565696006217747039926058567390734493319315472249088609110920068857313606028702302080433018601746120800378635599078723870166135037625690356052803163624379593619542274355048986351705998742037074533806808428896837838189028555803759155146126056725950058129824466468160167148519026249979853738837000452063912112970010760359087432218825709806780825687601959230641886662755405603847006706257229884479575635756971465923904381504583590698686473506367372741547493076206237512996791430910140738593354490599443129091721385614245931167446378064646645090101920979702206763974939790688928983867278877222894274624470514307337196430598883446505254172399268184177118657613582825820576455960895735206699519491824248921227497513441595524381786112130625070148027316626367555327152784322218792405394260728536186812954090720669515205931406304573995100872099076953105387018764266816509251859222486056810007677381042589183406063506168849814337000203104620873908103570972168975520267333129545670411246029040684073469984187705553414944761471582582057757240247321569168805469687122538116063142384099052444195486750472485841626470822230819152700746381887428239970143527141301225788909276359809131916385580573156305679561323315658690914773833028792258808746720666242242581507911170286802565570897944588855224337647437344208211288862986078803818367124172471101472046724601932271995754712666207559699281031557257064778924056105340878651479506353101781596789035233288740388657440044847457137390956006619732471952315820179981557274705317788389861059013840322782192575995271266845676574132154585985414072877752642653360065676397755609842213417803166585308258906708660629810224065935087175269620229457655351813090901088108218386439756104001737246883644353624863913300617949380617026207162777905956652507304374032597383637364060400227943806409323858062898710765194530569273456945865978721513353500908870913971384756504844823074686508970505338453754177451847872723005277566463200817616829888511283631864507070462070324373198826788767001576010496802893985681215072413836326895362162929514757541104915340712626782252514021370304436331971764297211691182185311027642839372507297340381746403302869125050705975018222212628412049620115691643016538626095632509472826709879354793962119266058593455425769337054958568950527263926996999022157335606563954586988135290673130301626030146781415846041792692348121780169697161807236516360987757664211125642230196662287446837668936619747992220733925419510087615877930855816636991035966181091135736067711612271406574984195434041581025496291330393667026002971844730585608434654805121282235571948231825621607988940330185105182616224091102892391616974878297146018360284346094726181436386102838052745842506901463138065085874942895471863699505695537394553111644575660919642033633332585673700892033441170530506135811194253635419654772804164)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [15421794621533366249231346986550563690840564429171394704864292865247891240721391401524,69453588596499879211936840316288655825412045341165320208552500713754618919417508622588351558719748664,1034939117892414147081856569457231607851957483960500770835406654604197343875071260220471753429,2545496090194601066081091697430,1034939117892414147081856569457231607851957483960500770835406654792364229846449062005138635709,69453588596506843862092554866952029444228314183651004574835296274615095531662574658298187194692647919,69453588567981374936170006287990162410129638981726949918781284600512708951465086825961596953726925820,21371833204223413466571432532461300727509846873990975865944053854651952321448301313023]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 57843606475409913871678118184266717789262602350789132553492451491350689905292580588413514509867773784190860664587980251823781793590818041579818313624280296292153383479095431867954353229008522222464526632181991212129236257713688398694780525367769539312532642906542896886330699048958357659686527872498467413783041909143712200833405286648038410957009720577268738418315317664933237604340722369433881337253650770552816317988138576737205137849276650180435676169832130549477902658987253379487273759235973017274413835131993477487585373346729765167586581297751435288258764217014783112003102619703646981036511366608692071386776570542072992891595662224554777430433862168054636251360036205782858464213886868722850374653072688405666338748508770930498393760923926105313097825370409098297642134385016394951543744198269595206429965235835225715373192433155182772895730066892400197389553229221743406026869949313206179484047019977067607398954773785711237569147892391895004402617002271670103418956436371100899035598739932726214388403075308278056876961747896842871343238935848517763789575234619940939722066917045443471838685267312675541041672646298241033203690356241206901932994187410307443578392222093998598002902077215975552081191974532893145025507126742891824835179193620494017755384730294525737063034732419285708632984800247607214538760978737333003836797696516160913687069629779363827940723809730190028355842753361678618006991699016302779962072346210346395846552198476903529369805901743564992998877444327738599863642869566550980303099686722775369340836525508654200054117215319696504423478171017182951766755065932041106517669551652680537445270618907045779620272717963405844197925857083738945918652044975694889053478183863580526673569475210815621556474658124504375840275177655420660674883146918144057972764452912615125713511728119802906081496055097765260919795956356575319995390235681314351918830852667587876568200680478835527310345706480607347520221185532639417426257590098433420627841502783790990251510962298641529724779792784571333523654066748944172119109680276625218250942045613928158909875707780363025720406989609364146913305840235001708707690601535517867547549655523045993299594434748176340624759703293039124299219291740261858122545097413899314993613073951248117983586689897637329114773188819401826383261336470529445885608691653974714045390944046572777602002555821588515725659410414316396370428449999743991217985572253352796684011068528891934361422996800657292427180301567084195457722659243864654169946901994364569475704480054723781932486858022477238319315278038250178002469642746255294999656317204989622877908449850281673534386915931853620381413390275094562959360882432633987474332735613207298396080403002470707744799818079708721655887654191229399564601950339649462115235757012329459469990812818994632478590341946321270691804704102760543691594522690869339392113637297486851534521601483109314144223670219987024874839922586)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1901693513631441251749557550396,721436678767127861083815524715741307753424016739188104,229802647553881499904861256279804761495070610504819957737664256528509659364756,1882543288761976886073967150199745946991989363314968292428298134276563091576700370,126335341539595003712899734301887172168288935615191016398554293817616471550046401393180115,16020937708525568283276546114850646196026267344247202443960005327392737360016738335635203248209364,229802647553869980971102858217376181537596978291772162121118967501399355669989,229802647553869980971102858217376181537596977480366836833743397850059831885292,68546619364560820774701187144948385670001381136015622247944598255715116095426763493390375473488767515215385443839]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 891657909473328625271817657212466311236131074774465827448960099702851021641398153831473695448280385172389188629829610360733011164833472848764662365005751310395342585880238299003839042764731087803309394919605438893144875570017433657134180463841488450969454257562067594230767609393823411519217891979382451582212998306113617495411190582734298971234246219030279042425517633768761733718414979297383029851796522167759299565859181676873886876770431529858250398675799740464255792382535304620377201704533118082131932856002118610657131166952673096766002269705589800486535766097634399197282161792062307864124937167665190986124872717312391343709006742929761370182008235715762941603654243882672255967589038872896386704736138125138061168341660384396612361119105023591448236931691040024994782161219922973438132489452596975320513610709019380363301987114667992991276859685780795839161173679495619760366541697191071760241170695874083243663433004978279433778950721040969923472024073875976418340209276097422605672904641818165175692211390486107193321318683692025812319415102248455788183668282160753752411796429473763349239392713366466309712540453169027613151571878934773816151394210000297250512904394471103339897952688171125601329435077180046031836425060321824452761453328143951696855522748921132731760837860256765106122158920860982458943710561739507967875029684417271769083051517572130509556567539252334598209521809734047612162621868545407728447435559005184258719459886204663060859724372406624410358331356552338376250263306171836422806144375041924257092880110693384712114978468230579671885098698299993313440675600583198411440441294356176772550723372402561846902868888653789327317092554478243030190639517512157734760019096051530177081580428165324013726777859987351591555272873079042713931235645830587030032575357330603660184963375151921920783414823953401405508823384924771783678437763162085120440233100724622696359727348365810528037293201603817321116661639042938778172728870780407330511212219906258412209118398789595626560008549168651632024385014209203749783408505606000771051982376356735280883490922040220637731599650266853775220039599674834930615688967724217514940475794255573371123269496689827755501424241852543979024588600246446369238471132277267801041011298530210976133232211747582644535803234472114114859033480644988954519719058631921645090016283476405116377890824273760925335080037689952672493241325171595920357823631466738061278398439878796896198489379005943030944301535627848190554629940620776830497449024764102551151223998722543154903723435001187384570265749328252808290959637448699189579331505693677369393268849412159696369123524636182795099017817521236154768610507929826320341459954674027003972078629176107619441340858134423953068565475130988023714918356020197626973016179529610628571784985532097186378002813890515514008479965373590945677759760538427722569764907493406433922282567997103659355089171545170866111782544)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [28052081000228269161511579372238303410351193540083834860641931063795498615]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 120 s23 15872 (Replay.Compact.unpack 120 15872 18540558683432292760545902857460305831419681188766664134012443518788124596563051496527935145872179508266895156181336286055495291476414667606361493839564204968862497421157757607668907244704568729254879056273781002331560517618961094364068627470708180943328850356939171544684748237835800842094421596795987767654007227748489594593142930294949516194860488598355294690667575958839483348388139586834479689755413138398808881357083173647089795992334266232790479666017050698617872313443041668619435869184321878153638210891385141608395739514205926029567780090076472564112652567803703784126257850574123026310925167361609205567448653057113038617465720876703708256800757)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300084518128332459930224355056603023745886081873457877352456 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))) 15991
  rw [show get s24 15991 = 32566525313674753300084518128332459930224355056603023745886081873457877352456 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300084518128332459930224355056603023745886081873457877352456)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300084518128332459930224355056603023745886081873457877352456 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300084518128332459930224355056603023745886081873457877352456 : Nat).testBit z.val → z.val=3 ∨ z.val=19 ∨ z.val=27 ∨ z.val=45 ∨ z.val=46 ∨ z.val=99 ∨ z.val=110 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=168 ∨ z.val=173 ∨ z.val=175 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b23,b49,b55,b61,b63,b65,b76,b77,b84,b86,b87,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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

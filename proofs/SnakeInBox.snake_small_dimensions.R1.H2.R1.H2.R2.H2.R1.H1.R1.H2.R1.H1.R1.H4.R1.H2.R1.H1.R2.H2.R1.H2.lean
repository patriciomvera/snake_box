import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R2_H2_R1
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

open Wedge CertFive Q7.FiveReach in
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 32768 in
theorem p1221TotalEq (port : Nat) (z : Fin 52 → Fin 128) {p : Path} {t u : List Nat}
    (hv : Physical u t p)
    (full : ∀ x,x∈u ↔ x∈([0,12,48,21,port]:List Nat))
    (idz : ∀ i,idAt p i=(z i).val+1)
    (pc : ∀ i,col p i=(z i).val%64) :
  let hit := fun n : Nat => ∃ i, (z i).val+1=n
  let seen := fun x : Nat => ∃ i, (z i).val%64=x
  let rk := fun n : Nat => if h : hit n then (Classical.choose h).val else 0
  let en := fun l : Nat => (z (if l=0 then 0 else 51)).val%64
  let A := fun n : Nat =>
    if n≤128 then hit n else if n≤256 then en ((n-129)/64)=(n-129)%64
    else if n≤280 then ∃ l i : Nat,l<2 ∧ i<6 ∧ 257+12*l+2*i+((en l).testBit i).toNat=n
    else if n≤344 then n-281∈[0,12,48,21,port]
    else if n≤408 then ¬seen (n-345)
    else if n≤1578 then (n-409)%18+1≤((List.range ((n-409)/18)).filter fun x => !decide (seen x)).length
    else if n≤1706 then rk (n-1578)/2%2=1
    else if n≤2090 then hit ((n-1707)%128+1) ∧ rk ((n-1707)%128+1)%3=(n-1707)/128
    else hit ((n-2091)%128+1) ∧ rk ((n-2091)%128+1)%5=(n-2091)/128
  ∀ f : Nat → Bool, (∀ n, 0<n → (f n = true ↔ A n)) →
    ∀ n, 0<n → f n=total t p u n := by
  intro hit seen rk en A f hf
  have gc (n : Nat) (hn : 0<n) (h128 : n≤128) :
      Q7.FiveReach.assign p n=true ↔ hit n := by
    rw [Q7.FiveReach.hit (show Q7.FiveReach.inside n from ⟨hn,h128⟩)]
    exact ⟨fun ⟨i,e⟩ => ⟨i,(idz i).symm.trans e⟩,fun ⟨i,e⟩ => ⟨i,(idz i).trans e⟩⟩
  have gg (n : Nat) (hn : 0<n) (h128 : n≤128) :
      Wedge.Glued.assign p n=true ↔ hit n := by
    rw [Wedge.Glued.hit (show Wedge.Glued.inside n from ⟨hn,h128⟩)]
    change (∃ i, Q7.FiveReach.idAt p i=n) ↔ hit n
    exact ⟨fun ⟨i,e⟩ => ⟨i,(idz i).symm.trans e⟩,fun ⟨i,e⟩ => ⟨i,(idz i).trans e⟩⟩
  have ec (l : Nat) : Q7.FiveReach.endCol p l=en l := by
    unfold Q7.FiveReach.endCol en
    split <;> simp_all [pc]
  have seenEq (x : Nat) : t.contains x = true ↔ seen x := by
    rw [List.contains_iff_mem,hv.sh.seen]
    exact ⟨fun ⟨i,e⟩ => ⟨i,(pc i).symm.trans e⟩,fun ⟨i,e⟩ => ⟨i,(pc i).trans e⟩⟩
  have cSeen (x : Nat) : t.contains x = decide (seen x) := by
    have h : t.contains x=true ↔ decide (seen x)=true := by rw [decide_eq_true_eq];exact seenEq x
    cases a : t.contains x <;> cases b : decide (seen x) <;> simp_all
  have rankEq (x : Nat) : Wedge.Glued.rank p x=rk x := by
    have eq : (∃ i, Wedge.Glued.idAt p i=x) ↔ hit x := by
      constructor
      · rintro ⟨i,h⟩
        have q : Q7.FiveReach.idAt p i=x := h
        exact ⟨i,(idz i).symm.trans q⟩
      · rintro ⟨i,h⟩
        have q : Q7.FiveReach.idAt p i=x := (idz i).trans h
        exact ⟨i,q⟩
    unfold Wedge.Glued.rank rk
    by_cases h : ∃ i, Wedge.Glued.idAt p i=x
    · have g : hit x := eq.mp h
      rw [dif_pos h,dif_pos g]
      have a : Q7.FiveReach.idAt p (Classical.choose h)=x := Classical.choose_spec h
      have b : Q7.FiveReach.idAt p (Classical.choose g)=x := (idz _).trans (Classical.choose_spec g)
      exact congrArg Fin.val (Q7.FiveReach.inj hv (a.trans b.symm))
    · rw [dif_neg h,dif_neg (fun g => h (eq.mpr g))]
  have missEq (x : Nat) :
      Wedge.Glued.miss t x = ((List.range x).filter fun y => !decide (seen y)).length := by
    unfold Wedge.Glued.miss
    have h : (fun y => !t.contains y)=(fun y => !decide (seen y)) := by
      funext y
      rw [cSeen]
    rw [h]
  have aEq (n : Nat) (hn : 0<n) : A n ↔ total t p u n=true := by
    by_cases h128 : n≤128
    · simp only [A,if_pos h128]
      rw [beforeF (by omega)]
      exact (gc n hn h128).symm
    · by_cases h256 : n≤256
      · simp only [A,if_neg h128,if_pos h256]
        rw [beforeF (by omega)]
        unfold Q7.FiveReach.assign
        simp only [if_neg h128,if_pos h256,decide_eq_true_eq,ec]
      · by_cases h280 : n≤280
        · simp only [A,if_neg h128,if_neg h256,if_pos h280]
          rw [beforeF h280]
          classical
          unfold Q7.FiveReach.assign
          rw [decide_eq_true_eq,if_neg h128,if_neg h256]
          simp only [CertFive.digit,ec]
        · by_cases h344 : n≤344
          · simp only [A,if_neg h128,if_neg h256,if_neg h280,if_pos h344]
            rw [small _ (by omega)]
            unfold Wedge.Glued.counter Q7.FiveReach.start
            simp only [if_pos h344,if_neg h280,decide_eq_true_eq,full]
          · by_cases h408 : n≤408
            · simp only [A,if_neg h128,if_neg h256,if_neg h280,if_neg h344,if_pos h408]
              rw [small _ (by omega)]
              unfold Wedge.Glued.counter
              simp only [if_neg h344,if_pos h408,cSeen,Bool.not_eq_true',decide_eq_false_iff_not]
            · by_cases h1578 : n≤1578
              · simp only [A,if_neg h128,if_neg h256,if_neg h280,if_neg h344,if_neg h408,if_pos h1578]
                rw [small _ h1578]
                unfold Wedge.Glued.counter
                simp only [if_neg h344,if_neg h408,decide_eq_true_eq,missEq]
              · by_cases h1706 : n≤1706
                · simp only [A,if_neg h128,if_neg h256,if_neg h280,if_neg h344,if_neg h408,if_neg h1578,if_pos h1706]
                  unfold total Wedge.Glued.extend Q7.FiveReach.middle Wedge.Glued.phase
                  simp only [if_pos h1706,if_neg h1578,decide_eq_true_eq,rankEq]
                · by_cases h2090 : n≤2090
                  · simp only [A,if_neg h128,if_neg h256,if_neg h280,if_neg h344,if_neg h408,if_neg h1578,if_neg h1706,if_pos h2090]
                    unfold total Wedge.Glued.extend Wedge.Glued.fill Wedge.Glued.label
                    have b : n≤1706+384 := h2090
                    simp only [if_neg h1706,if_pos b,decide_eq_true_eq,rankEq]
                    have e : n-1706-1=n-1707 := by omega
                    rw [e]
                    have v := Nat.mod_lt (n-1707) (show 0<128 by decide)
                    rw [gg ((n-1707)%128+1) (by omega) (by omega)]
                  · simp only [A,if_neg h128,if_neg h256,if_neg h280,if_neg h344,if_neg h408,if_neg h1578,if_neg h1706,if_neg h2090]
                    unfold total Wedge.Glued.extend Wedge.Glued.fill Wedge.Glued.label
                    have b : ¬n≤1706+384 := h2090
                    simp only [if_neg h1706,if_neg b,decide_eq_true_eq,rankEq]
                    have e : n-(1706+384)-1=n-2091 := by omega
                    rw [e]
                    have v := Nat.mod_lt (n-2091) (show 0<128 by decide)
                    rw [gg ((n-2091)%128+1) (by omega) (by omega)]
  intro n hn
  have h : f n=true ↔ total t p u n=true := (hf n hn).trans (aEq n hn)
  cases e : f n <;> cases g : total t p u n <;> simp_all
namespace P1221CollectivePhysical
open Q7.FiveReach CertFive Wedge
open OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1 (p1221Roots)

noncomputable def u {p : Path} {d t} (h : Physical d t p) := up h (total t) (fun {_ _} b => beforeF b)
noncomputable def lo {p : Path} {d t} (h : Physical d t p) := low h (total t) (fun {_ _} b => beforeF b)
noncomputable def cy {p : Path} {d t} (h : Physical d t p) := cycle h (total t) (fun {_ _} b => beforeF b)
noncomputable def bi {p : Path} {d t} (h : Physical d t p) := bitC h (total t) (fun {_ _} b => beforeF b)
noncomputable def co {p : Path} {d t} (h : Physical d t p) := conC h (total t) (fun {_ _} b => beforeF b)

def code1504 : List Nat := [0x3f01f00e805c, 0x3f01f00e803c, 0x7e01f80f8074, 0x3f01f00d805c, 0x3f01f00d803c, 0x7e01f80f806c, 0x7e01f80f805c, 0x7e01f80f803c, 0x4001f00e805c, 0x4001f00e803c, 0x7e02000f8074, 0x4001f00d805c, 0x4001f00d803c, 0x7e02000f806c, 0x7e02000f805c, 0x7e02000f803c, 0x7e01f00e805c, 0x7e01f00e803c, 0x7e01f00d805c, 0x7e01f00d803c, 0xbd83ec0fe07c03981ac0b603b, 0xbd83ec0fa07c03981ac0b603b, 0xbd83ec0fe07d03e01ac0b603b, 0xbd83ec0fe07d03e01cc0b603b, 0xbd83ec0fe07d03e01cc0d603b, 0xbd83ec0fe07d03e01cc0d605b, 0xbd81fc0fa07c03981ac0b603b, 0x4102000fc07c, 0x40617c, 0x40e17c, 0x41a17c, 0x42217c]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1504 : ∀ i : Fin 32, (Classical.choose p1221Roots) (1504+i.val) = code1504[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1504 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (1504+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1504 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 61 [62, 57, 45] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 61 [62, 57, 29] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 61 [62, 57, 125] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 61 [62, 53, 45] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 61 [62, 53, 29] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 61 [62, 53, 125] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 61 [62, 45, 125] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 61 [62, 29, 125] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 61 [63, 57, 45] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 61 [63, 57, 29] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 61 [63, 57, 125] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 61 [63, 53, 45] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 61 [63, 53, 29] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 61 [63, 53, 125] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 61 [63, 45, 125] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 61 [63, 29, 125] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 61 [57, 45, 125] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 61 [57, 29, 125] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 61 [53, 45, 125] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 61 [53, 29, 125] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(lo h 61 [63, 57, 53, 45, 29, 125] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(lo h 61 [62, 57, 53, 45, 29, 125] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(lo h 61 [62, 63, 53, 45, 29, 125] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(lo h 61 [62, 63, 57, 45, 29, 125] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(lo h 61 [62, 63, 57, 53, 29, 125] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(lo h 61 [62, 63, 57, 53, 45, 125] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(lo h 61 [62, 63, 57, 53, 45, 29] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(cy h [61, 62, 63, 64] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bi h 60 0 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 60 0 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bi h 60 0 2 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bi h 60 0 3 (by decide)),by decide,by decide⟩

def code1536 : List Nat := [0x42a17c, 0x43217c, 0x4101f80f8076, 0x4101f80f806e, 0x4101f80f805e, 0x4101f80f803e, 0x3f01f00ec06e, 0x3f01f00ec05e, 0x3f01f00ec03e, 0x3f01f00dc05e, 0x3f01f00bc03e, 0x4101f80ec06e, 0x4101f80ec05e, 0x4101f80ec03e, 0x4101f80dc05e, 0x4101f80bc03e, 0x3f01d80dc05e, 0x3f01d80bc03e, 0xbe83f410207e03a81b40ba03d, 0xbe83f40fc07b03a81b40ba03d, 0xbe83f410207e03d81b40ba03d, 0xbe83f410207e03d81d40ba03d, 0xbe83f410207e03d81d40da03d, 0xbe83f410207e03d81d40da05d, 0x40a17e, 0x40e17e, 0x414208, 0x41a17e, 0x42217e, 0x42a17e, 0x43217e, 0x4102000f8078]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1536 : ∀ i : Fin 32, (Classical.choose p1221Roots) (1536+i.val) = code1536[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1536 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (1536+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1536 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bi h 60 0 4 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bi h 60 0 5 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 62 [61, 64, 58] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 62 [61, 64, 54] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 62 [61, 64, 46] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 62 [61, 64, 30] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 62 [61, 58, 54] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 62 [61, 58, 46] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 62 [61, 58, 30] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 62 [61, 54, 46] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 62 [61, 46, 30] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 62 [64, 58, 54] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 62 [64, 58, 46] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 62 [64, 58, 30] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 62 [64, 54, 46] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 62 [64, 46, 30] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 62 [58, 54, 46] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 62 [58, 46, 30] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(lo h 62 [64, 58, 54, 46, 30, 126] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(lo h 62 [61, 58, 54, 46, 30, 126] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(lo h 62 [61, 64, 54, 46, 30, 126] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(lo h 62 [61, 64, 58, 46, 30, 126] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(lo h 62 [61, 64, 58, 54, 30, 126] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(lo h 62 [61, 64, 58, 54, 46, 126] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bi h 61 0 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bi h 61 0 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(co h 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bi h 61 0 2 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bi h 61 0 3 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 61 0 4 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bi h 61 0 5 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 63 [64, 61, 59] (by decide)),by decide,by decide⟩

def code1568 : List Nat := [0x4102000f8070, 0x4102000f8060, 0x4102000f8040, 0x4102000f0070, 0x4102000f0060, 0x4102000f0040, 0x4102000e0060, 0x4102000e0040, 0x4102000c0040, 0x4001f00f0070, 0x4001f00f0060, 0x4001f00f0040, 0x4001f00e0060, 0x4001f00e0040, 0x4001f00c0040, 0x4001e00e0060, 0x4001e00e0040, 0x4001e00c0040, 0x4001c00c0040, 0xbf83fc10007b03b81bc0be03f, 0xbf83fc10208003b81bc0be03f, 0xbf83fc10208003d81bc0be03f, 0xbf83fc10208003d81dc0be03f, 0xbf83fc10208003d81dc0de03f, 0xbf83fc10208003d81dc0de05f, 0x406180, 0x40c204, 0x412180, 0x41a180, 0x422180, 0x42a180, 0x432180]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1568 : ∀ i : Fin 32, (Classical.choose p1221Roots) (1568+i.val) = code1568[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1568 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (1568+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1568 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 63 [64, 61, 55] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 63 [64, 61, 47] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 63 [64, 61, 31] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 63 [64, 59, 55] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 63 [64, 59, 47] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 63 [64, 59, 31] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 63 [64, 55, 47] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 63 [64, 55, 31] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 63 [64, 47, 31] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 63 [61, 59, 55] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 63 [61, 59, 47] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 63 [61, 59, 31] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 63 [61, 55, 47] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 63 [61, 55, 31] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 63 [61, 47, 31] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 63 [59, 55, 47] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 63 [59, 55, 31] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 63 [59, 47, 31] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 63 [55, 47, 31] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(lo h 63 [61, 59, 55, 47, 31, 127] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(lo h 63 [64, 59, 55, 47, 31, 127] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(lo h 63 [64, 61, 55, 47, 31, 127] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(lo h 63 [64, 61, 59, 47, 31, 127] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(lo h 63 [64, 61, 59, 55, 31, 127] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(lo h 63 [64, 61, 59, 55, 47, 127] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bi h 62 0 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(co h 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bi h 62 0 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bi h 62 0 2 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 62 0 3 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bi h 62 0 4 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bi h 62 0 5 (by decide)),by decide,by decide⟩

def code1600 : List Nat := [0x4102000fc07a, 0x4102000fc072, 0x4102000fc062, 0x4102000fc042, 0x4102000f4072, 0x4102000f4062, 0x4102000f4042, 0x4102000e4062, 0x4102000e4042, 0x4102000c4042, 0x4101f80f4072, 0x4101f80f4062, 0x4101f80f4042, 0x4101f80e4062, 0x4101f80e4042, 0x4101f80c4042, 0x4101e80e4062, 0x4101e80e4042, 0x4101e80c4042, 0x4101c80c4042, 0xc0840410407d03c81c40c2041, 0xc0840410407f03c81c40c2041, 0xc0840410407f03e81c40c2041, 0xc0840410407f03e81e40c2041, 0xc0840410407f03e81e40e2041, 0xc0840410407f03e81e40e2061, 0x40a182, 0x412182, 0x41a182, 0x422182, 0x42a182, 0x432182]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1600 : ∀ i : Fin 32, (Classical.choose p1221Roots) (1600+i.val) = code1600[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1600 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (1600+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1600 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 64 [63, 62, 60] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 64 [63, 62, 56] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 64 [63, 62, 48] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 64 [63, 62, 32] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 64 [63, 60, 56] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 64 [63, 60, 48] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 64 [63, 60, 32] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 64 [63, 56, 48] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 64 [63, 56, 32] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 64 [63, 48, 32] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 64 [62, 60, 56] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 64 [62, 60, 48] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 64 [62, 60, 32] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 64 [62, 56, 48] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 64 [62, 56, 32] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 64 [62, 48, 32] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 64 [60, 56, 48] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 64 [60, 56, 32] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 64 [60, 48, 32] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 64 [56, 48, 32] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(lo h 64 [62, 60, 56, 48, 32, 128] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(lo h 64 [63, 60, 56, 48, 32, 128] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(lo h 64 [63, 62, 56, 48, 32, 128] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(lo h 64 [63, 62, 60, 48, 32, 128] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(lo h 64 [63, 62, 60, 56, 32, 128] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(lo h 64 [63, 62, 60, 56, 48, 128] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bi h 63 0 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bi h 63 0 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bi h 63 0 2 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 63 0 3 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bi h 63 0 4 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bi h 63 0 5 (by decide)),by decide,by decide⟩

def code1632 : List Nat := [0x440218108004, 0x460218108004, 0x4a0218108004, 0x520218108004, 0x620218108004, 0x460220108004, 0x4a0220108004, 0x520220108004, 0x620220108004, 0xc1830c146093045821c10a084, 0x436184, 0x43c21c, 0x43e184, 0x444220, 0x446184, 0x44c224, 0x44e184, 0x454228, 0x456184, 0x45c22c, 0x45e184, 0x464230, 0x47022810c084, 0x4b022810c084, 0x53022810c084, 0x63022810c084, 0x4b023810c084, 0x63023810c084, 0x53025810c084, 0x63025810c084, 0x63029810c084, 0xc2831414a095046822410c005]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1632 : ∀ i : Fin 32, (Classical.choose p1221Roots) (1632+i.val) = code1632[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1632 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (1632+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1632 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 65 [66, 67, 1] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 65 [66, 69, 1] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 65 [66, 73, 1] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 65 [66, 81, 1] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 65 [66, 97, 1] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 65 [67, 69, 1] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 65 [67, 73, 1] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 65 [67, 81, 1] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 65 [67, 97, 1] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(lo h 65 [66, 67, 69, 73, 81, 97] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bi h 0 1 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(co h 6 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bi h 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(co h 7 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bi h 0 1 2 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(co h 8 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bi h 0 1 3 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(co h 9 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bi h 0 1 4 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(co h 10 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bi h 0 1 5 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(co h 11 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 66 [65, 68, 70] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 66 [65, 68, 74] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 66 [65, 68, 82] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 66 [65, 68, 98] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 66 [65, 70, 74] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 66 [65, 70, 98] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 66 [65, 74, 82] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 66 [65, 74, 98] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 66 [65, 82, 98] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(lo h 66 [68, 70, 74, 82, 98, 2] (by decide)),by decide,by decide⟩

def code1664 : List Nat := [0x43a186, 0x43e186, 0x446186, 0x44e186, 0x456186, 0x45e186, 0x480228110084, 0x4c0228110084, 0x540228110084, 0x640228110084, 0x4c0240110084, 0x540240110084, 0x640240110084, 0x540260110084, 0x640260110084, 0x6402a0110084, 0xc3831c14e0970478224110007, 0x436188, 0x442188, 0x446188, 0x44e188, 0x456188, 0x45e188, 0x4d0248114088, 0x550248114088, 0x650248114088, 0x550268114088, 0x650268114088, 0x6502a8114088, 0x4d0248114086, 0x550248114086, 0x650248114086]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1664 : ∀ i : Fin 32, (Classical.choose p1221Roots) (1664+i.val) = code1664[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1664 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (1664+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1664 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bi h 1 1 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bi h 1 1 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bi h 1 1 2 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bi h 1 1 3 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bi h 1 1 4 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bi h 1 1 5 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 67 [68, 65, 71] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 67 [68, 65, 75] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 67 [68, 65, 83] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 67 [68, 65, 99] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 67 [65, 71, 75] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 67 [65, 71, 83] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 67 [65, 71, 99] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 67 [65, 75, 83] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 67 [65, 75, 99] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 67 [65, 83, 99] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(lo h 67 [68, 71, 75, 83, 99, 3] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(bi h 2 1 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bi h 2 1 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bi h 2 1 2 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bi h 2 1 3 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bi h 2 1 4 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bi h 2 1 5 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 68 [67, 72, 76] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 68 [67, 72, 84] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 68 [67, 72, 100] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 68 [67, 76, 84] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 68 [67, 76, 100] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 68 [67, 84, 100] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 68 [66, 72, 76] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 68 [66, 72, 84] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 68 [66, 72, 100] (by decide)),by decide,by decide⟩

def code1696 : List Nat := [0x550268114086, 0x650268114086, 0x6502a8114086, 0x55026812408a, 0x65026812408a, 0x6502a812408a, 0x6502a813408a, 0xc48324152099048822810a009, 0xc48324152099048822810e009, 0xc48324152099045021c10a009, 0xc48324152091045021c10a009, 0xc48324132091045021c10a009, 0xc482a4132091045021c10a009, 0x51026812408a, 0x69032812408a, 0x5d02a813408a, 0x6d032813408a, 0x75032815408a, 0x43a18a, 0x44218a, 0x44618a, 0x44e18a, 0x45618a, 0x45e18a, 0x4e0238118084, 0x4e0240118084, 0x560270118084, 0x660270118084, 0x57024811c086, 0x57027812408e, 0x6702b812408e, 0x57027811c086]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1696 : ∀ i : Fin 32, (Classical.choose p1221Roots) (1696+i.val) = code1696[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1696 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (1696+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1696 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 68 [66, 76, 84] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 68 [66, 76, 100] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 68 [66, 84, 100] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 68 [72, 76, 84] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 68 [72, 76, 100] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 68 [72, 84, 100] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 68 [76, 84, 100] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(lo h 68 [66, 72, 76, 84, 100, 4] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(lo h 68 [67, 72, 76, 84, 100, 4] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(lo h 68 [67, 66, 76, 84, 100, 4] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(lo h 68 [67, 66, 72, 84, 100, 4] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(lo h 68 [67, 66, 72, 76, 100, 4] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(lo h 68 [67, 66, 72, 76, 84, 4] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(cy h [68, 72, 76, 80] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(cy h [68, 72, 100, 104] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(cy h [68, 76, 84, 92] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(cy h [68, 76, 100, 108] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(cy h [68, 84, 100, 116] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bi h 3 1 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bi h 3 1 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bi h 3 1 2 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bi h 3 1 3 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bi h 3 1 4 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bi h 3 1 5 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 69 [70, 65, 77] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 69 [71, 65, 77] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 69 [65, 77, 85] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 69 [65, 77, 101] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 70 [72, 66, 86] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 70 [72, 78, 86] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 70 [72, 86, 102] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 70 [66, 78, 86] (by decide)),by decide,by decide⟩

def code1728 : List Nat := [0x6702b811c086, 0x6702b813c08e, 0xc6833413a091047022c10a00d, 0x43a18e, 0x43e18e, 0x44a18e, 0x44e18e, 0x45618e, 0x45e18e, 0x500248120088, 0x580248120088, 0x680248120088, 0x580280124090, 0x680280124090, 0x6802c0124090, 0x580280120088, 0x680280120088, 0x6802c0120088, 0x6802c0140090, 0xc7833c15e09f048022c10e00f, 0xc7833c15e09f048824011600f, 0xc7833c15e091048022c10e00f, 0xc7833c13e091048022c10e00f, 0xc782bc13e091048022c10e00f, 0x690340124090, 0x780340160090, 0x436190, 0x442190, 0x44a190, 0x44e190, 0x456190, 0x45e190]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1728 : ∀ i : Fin 32, (Classical.choose p1221Roots) (1728+i.val) = code1728[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1728 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (1728+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1728 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 70 [66, 86, 102] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 70 [78, 86, 102] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(lo h 70 [69, 72, 66, 78, 102, 6] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bi h 5 1 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bi h 5 1 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bi h 5 1 2 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bi h 5 1 3 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(bi h 5 1 4 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(bi h 5 1 5 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 71 [72, 67, 79] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 71 [72, 67, 87] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 71 [72, 67, 103] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 71 [72, 79, 87] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 71 [72, 79, 103] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 71 [72, 87, 103] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 71 [67, 79, 87] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 71 [67, 79, 103] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 71 [67, 87, 103] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 71 [79, 87, 103] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(lo h 71 [69, 67, 79, 87, 103, 7] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(lo h 71 [72, 69, 79, 87, 103, 7] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(lo h 71 [72, 69, 67, 87, 103, 7] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(lo h 71 [72, 69, 67, 79, 103, 7] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(lo h 71 [72, 69, 67, 79, 87, 7] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(cy h [71, 72, 103, 104] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(cy h [71, 87, 103, 119] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bi h 6 1 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bi h 6 1 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bi h 6 1 2 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 6 1 3 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bi h 6 1 4 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bi h 6 1 5 (by decide)),by decide,by decide⟩

def code1760 : List Nat := [0x49024011c08a, 0x51024812008e, 0x69024812008e, 0x49024011c012, 0x51024812008a, 0x59024812008a, 0x69024812008a, 0x490240114012, 0x590288124090, 0x690288124090, 0x510248120012, 0x6902c8124090, 0x590248120012, 0x690248120012, 0x51024811c08a, 0x69024811c08a, 0x490238114012, 0x69028812408e, 0x51024811c012, 0x69024811c012, 0x59028812408a, 0x69028812408a, 0x510248114012, 0x6902c812408a, 0x590248114012, 0x690248114012, 0x6902c8144092, 0x590288124012, 0x690288124012, 0x6902c8124012, 0xc883441620a10490234112011, 0xc883441620a1049023c112011]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1760 : ∀ i : Fin 32, (Classical.choose p1221Roots) (1760+i.val) = code1760[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1760 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (1760+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1760 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 72 [71, 70, 68] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 72 [71, 70, 80] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 72 [71, 70, 104] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 72 [71, 70, 8] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 72 [71, 68, 80] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 72 [71, 68, 88] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 72 [71, 68, 104] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 72 [71, 68, 8] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 72 [71, 80, 88] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 72 [71, 80, 104] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 72 [71, 80, 8] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 72 [71, 88, 104] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 72 [71, 88, 8] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 72 [71, 104, 8] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 72 [70, 68, 80] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 72 [70, 68, 104] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 72 [70, 68, 8] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 72 [70, 80, 104] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 72 [70, 80, 8] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 72 [70, 104, 8] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 72 [68, 80, 88] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 72 [68, 80, 104] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 72 [68, 80, 8] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 72 [68, 88, 104] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 72 [68, 88, 8] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 72 [68, 104, 8] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 72 [80, 88, 104] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 72 [80, 88, 8] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 72 [80, 104, 8] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 72 [88, 104, 8] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(lo h 72 [70, 68, 80, 88, 104, 8] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(lo h 72 [71, 68, 80, 88, 104, 8] (by decide)),by decide,by decide⟩

def code1792 : List Nat := [0xc883441620a1049023c11a011, 0xc883441620920478234112011, 0xc883441420920478234112011, 0xc882c41420920478234112011, 0xc883441620a1049023c11a089, 0x710348144092, 0x43a192, 0x442192, 0x44a192, 0x44e192, 0x456192, 0x45e192, 0x4e0258128084, 0x4e0260128084, 0x5a0270128084, 0x6a0270128084, 0x4f026812c086, 0x5b0278134096, 0x6b0278134096, 0x5b026812c086, 0x6b026812c086, 0x6b02d8134096, 0x5b027812c086, 0x6b027812c086, 0x6b02d813c096, 0x6b02d812c086, 0xca835416a09d04b024c10a015, 0xca835416a09904b024c10a015, 0xca835416a09d04c8258126015, 0xca835413a09904b024c10a015, 0xca82d413a09904b024c10a015, 0x5d02d8134096]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1792 : ∀ i : Fin 32, (Classical.choose p1221Roots) (1792+i.val) = code1792[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1792 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (1792+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1792 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(lo h 72 [71, 70, 80, 88, 104, 8] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(lo h 72 [71, 70, 68, 88, 104, 8] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(lo h 72 [71, 70, 68, 80, 104, 8] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(lo h 72 [71, 70, 68, 80, 88, 8] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(lo h 72 [71, 70, 68, 80, 88, 104] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(cy h [72, 80, 104, 112] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bi h 7 1 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(bi h 7 1 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(bi h 7 1 2 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(bi h 7 1 3 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bi h 7 1 4 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bi h 7 1 5 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 73 [74, 77, 65] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 73 [75, 77, 65] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 73 [77, 65, 89] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 73 [77, 65, 105] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 74 [76, 78, 66] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 74 [76, 78, 90] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 74 [76, 78, 106] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 74 [76, 66, 90] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 74 [76, 66, 106] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 74 [76, 90, 106] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 74 [78, 66, 90] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 74 [78, 66, 106] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 74 [78, 90, 106] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 74 [66, 90, 106] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(lo h 74 [73, 78, 66, 90, 106, 10] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(lo h 74 [73, 76, 66, 90, 106, 10] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(lo h 74 [73, 76, 78, 90, 106, 10] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(lo h 74 [73, 76, 78, 66, 106, 10] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(lo h 74 [73, 76, 78, 66, 90, 10] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(cy h [74, 76, 90, 92] (by decide)),by decide,by decide⟩

def code1824 : List Nat := [0x6d0358134096, 0x7b035816c096, 0x43a196, 0x43e196, 0x446196, 0x452196, 0x456196, 0x45e196, 0x500268130088, 0x5c0280134098, 0x6c0280134098, 0x5c0268130088, 0x6c0268130088, 0x6c02e0134098, 0x5c0280130088, 0x6c0280130088, 0x6c02e0140098, 0x6c02e0130088, 0xcb835c16e09f04c024c10e017, 0xcb835c16e09904c024c10e017, 0xcb835c16e09f04c8260126017, 0xcb835c13e09904c024c10e017, 0xcb82dc13e09904c024c10e017, 0x5d02e0134098, 0x6d0360134098, 0x7c0360170098, 0x436198, 0x442198, 0x446198, 0x452198, 0x456198, 0x45e198]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1824 : ∀ i : Fin 32, (Classical.choose p1221Roots) (1824+i.val) = code1824[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1824 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (1824+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1824 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(cy h [74, 76, 106, 108] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(cy h [74, 90, 106, 122] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bi h 9 1 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bi h 9 1 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bi h 9 1 2 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bi h 9 1 3 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bi h 9 1 4 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(bi h 9 1 5 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 75 [76, 79, 67] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 75 [76, 79, 91] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 75 [76, 79, 107] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 75 [76, 67, 91] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 75 [76, 67, 107] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 75 [76, 91, 107] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 75 [79, 67, 91] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 75 [79, 67, 107] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 75 [79, 91, 107] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 75 [67, 91, 107] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(lo h 75 [73, 79, 67, 91, 107, 11] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(lo h 75 [76, 73, 67, 91, 107, 11] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(lo h 75 [76, 73, 79, 91, 107, 11] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(lo h 75 [76, 73, 79, 67, 107, 11] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(lo h 75 [76, 73, 79, 67, 91, 11] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(cy h [75, 76, 91, 92] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(cy h [75, 76, 107, 108] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(cy h [75, 91, 107, 123] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bi h 10 1 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bi h 10 1 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bi h 10 1 2 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 10 1 3 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bi h 10 1 4 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bi h 10 1 5 (by decide)),by decide,by decide⟩

def code1856 : List Nat := [0x510268130096, 0x4d026012c08a, 0x5d0268130096, 0x6d0268130096, 0x4d026012c01a, 0x51026813008a, 0x5d0288134098, 0x6d0288134098, 0x51026813001a, 0x5d026813008a, 0x6d026813008a, 0x4d026011401a, 0x6d02e8134098, 0x5d026813001a, 0x6d026813001a, 0x51026812c08a, 0x5d0288134096, 0x6d0288134096, 0x51026812c01a, 0x5d026812c08a, 0x6d026812c08a, 0x4d025811401a, 0x6d02e8134096, 0x5d026812c01a, 0x6d026812c01a, 0x5d028813408a, 0x6d028813408a, 0x51026811401a, 0x6d02e814409a, 0x5d028813401a, 0x6d028813401a, 0x6d02e813408a]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1856 : ∀ i : Fin 32, (Classical.choose p1221Roots) (1856+i.val) = code1856[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1856 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (1856+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1856 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 76 [75, 74, 80] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 76 [75, 74, 68] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 76 [75, 74, 92] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 76 [75, 74, 108] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 76 [75, 74, 12] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 76 [75, 80, 68] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 76 [75, 80, 92] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 76 [75, 80, 108] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 76 [75, 80, 12] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 76 [75, 68, 92] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 76 [75, 68, 108] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 76 [75, 68, 12] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 76 [75, 92, 108] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 76 [75, 92, 12] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 76 [75, 108, 12] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 76 [74, 80, 68] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 76 [74, 80, 92] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 76 [74, 80, 108] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 76 [74, 80, 12] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 76 [74, 68, 92] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 76 [74, 68, 108] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 76 [74, 68, 12] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 76 [74, 92, 108] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 76 [74, 92, 12] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 76 [74, 108, 12] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 76 [80, 68, 92] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 76 [80, 68, 108] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 76 [80, 68, 12] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 76 [80, 92, 108] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 76 [80, 92, 12] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 76 [80, 108, 12] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 76 [68, 92, 108] (by decide)),by decide,by decide⟩

def code1888 : List Nat := [0x5d026811401a, 0x6d026811401a, 0x6d02e813401a, 0xcc83641720a104d0254112019, 0xcc83641720a104d025c112019, 0xcc836417209a04b8254112019, 0xcc83641720a104d025c12a019, 0xcc836414209a04b8254112019, 0xcc82e414209a04b8254112019, 0xcc83641720a104d025c12a089, 0x6102e814409a, 0x71036814409a, 0x7d036817409a, 0x43a19a, 0x44219a, 0x44619a, 0x45219a, 0x45619a, 0x45e19a, 0x50027813801c, 0x4f027012801c, 0x4f027011801c, 0x5e027813801c, 0x6e027813801c, 0x50027012801c, 0x50027011801c, 0x5e028013801c, 0x6e028013801c, 0x5e027012801c, 0x6e027012801c, 0x5e027011801c, 0x6e027011801c]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1888 : ∀ i : Fin 32, (Classical.choose p1221Roots) (1888+i.val) = code1888[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1888 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (1888+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1888 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 76 [68, 92, 12] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 76 [68, 108, 12] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 76 [92, 108, 12] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(lo h 76 [74, 80, 68, 92, 108, 12] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(lo h 76 [75, 80, 68, 92, 108, 12] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(lo h 76 [75, 74, 68, 92, 108, 12] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(lo h 76 [75, 74, 80, 92, 108, 12] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(lo h 76 [75, 74, 80, 68, 108, 12] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(lo h 76 [75, 74, 80, 68, 92, 12] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(lo h 76 [75, 74, 80, 68, 92, 108] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(cy h [76, 80, 92, 96] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(cy h [76, 80, 108, 112] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(cy h [76, 92, 108, 124] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bi h 11 1 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bi h 11 1 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bi h 11 1 2 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bi h 11 1 3 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(bi h 11 1 4 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bi h 11 1 5 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 77 [78, 79, 13] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 77 [78, 73, 13] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 77 [78, 69, 13] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 77 [78, 93, 13] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 77 [78, 109, 13] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 77 [79, 73, 13] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 77 [79, 69, 13] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 77 [79, 93, 13] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 77 [79, 109, 13] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 77 [73, 93, 13] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 77 [73, 109, 13] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 77 [69, 93, 13] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 77 [69, 109, 13] (by decide)),by decide,by decide⟩

def code1920 : List Nat := [0x6e02f013801c, 0xcd836c17609f04e827012608b, 0x43619c, 0x43e19c, 0x44a19c, 0x45219c, 0x45619c, 0x45e19c, 0x510278138096, 0x51027813808e, 0x5f028813c09c, 0x6f028813c09c, 0x4f027012c08e, 0x5f0278138096, 0x6f0278138096, 0x6f027813808e, 0x6f02f813c09c, 0xce837417a0a104f025411a01d, 0x43a19e, 0x43e19e, 0x44a19e, 0x45219e, 0x45619e, 0x45e19e, 0x510280138098, 0x510280138090, 0x60028814009c, 0x70028814009c, 0x500270130090, 0x600280138098, 0x700280138098, 0x600280138090]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1920 : ∀ i : Fin 32, (Classical.choose p1221Roots) (1920+i.val) = code1920[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1920 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (1920+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1920 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 77 [93, 109, 13] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(lo h 77 [78, 79, 73, 69, 93, 109] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bi h 12 1 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bi h 12 1 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bi h 12 1 2 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bi h 12 1 3 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bi h 12 1 4 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(bi h 12 1 5 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 78 [77, 80, 74] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 78 [77, 80, 70] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 78 [77, 80, 94] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 78 [77, 80, 110] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 78 [77, 74, 70] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 78 [77, 74, 94] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 78 [77, 74, 110] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 78 [77, 70, 110] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 78 [77, 94, 110] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(lo h 78 [80, 74, 70, 94, 110, 14] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bi h 13 1 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bi h 13 1 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bi h 13 1 2 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bi h 13 1 3 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bi h 13 1 4 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bi h 13 1 5 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 79 [80, 77, 75] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 79 [80, 77, 71] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 79 [80, 77, 95] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 79 [80, 77, 111] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 79 [77, 75, 71] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 79 [77, 75, 95] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 79 [77, 75, 111] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 79 [77, 71, 95] (by decide)),by decide,by decide⟩

def code1952 : List Nat := [0x700280138090, 0x70030014009c, 0xcf837c17e0a1050025c11e01f, 0x4361a0, 0x4421a0, 0x44a1a0, 0x4521a0, 0x4561a0, 0x45e1a0, 0x510280134092, 0x61028814009a, 0x71028814009a, 0x610288140092, 0x710288140092, 0x7103081440a0, 0x510278134092, 0x61028813c09a, 0x71028813c09a, 0x61028813c092, 0x71028813c092, 0x71030814409e, 0x610288134092, 0x710288134092, 0x71030814409a, 0x710308144092, 0x710308144022, 0xd083841820a204e8264122021, 0xd083841820a204f8264122021, 0xd083841820a204f8274122021, 0xd083841820a204f8274132021, 0xd0838414409f04e8264122021, 0xd0830414409f04e8264122021]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1952 : ∀ i : Fin 32, (Classical.choose p1221Roots) (1952+i.val) = code1952[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1952 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (1952+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1952 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 79 [77, 71, 111] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 79 [77, 95, 111] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(lo h 79 [80, 75, 71, 95, 111, 15] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bi h 14 1 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bi h 14 1 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bi h 14 1 2 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bi h 14 1 3 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(bi h 14 1 4 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(bi h 14 1 5 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 80 [79, 76, 72] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 80 [79, 76, 96] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 80 [79, 76, 112] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 80 [79, 72, 96] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 80 [79, 72, 112] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 80 [79, 96, 112] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 80 [78, 76, 72] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 80 [78, 76, 96] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 80 [78, 76, 112] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 80 [78, 72, 96] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 80 [78, 72, 112] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 80 [78, 96, 112] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 80 [76, 72, 96] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 80 [76, 72, 112] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 80 [76, 96, 112] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 80 [72, 96, 112] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 80 [96, 112, 16] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(lo h 80 [78, 76, 72, 96, 112, 16] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(lo h 80 [79, 76, 72, 96, 112, 16] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(lo h 80 [79, 78, 72, 96, 112, 16] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(lo h 80 [79, 78, 76, 96, 112, 16] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(lo h 80 [79, 78, 76, 72, 112, 16] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(lo h 80 [79, 78, 76, 72, 96, 16] (by decide)),by decide,by decide⟩

def code1984 : List Nat := [0x8103881840a2, 0x43a1a2, 0x4421a2, 0x44a1a2, 0x4521a2, 0x4561a2, 0x45e1a2, 0x720298148084, 0x7202a0148084, 0x7202b0148084, 0x7202d0148084, 0x5b02b81540a6, 0x5702a814c086, 0x7302b81540a6, 0x5b02b814c086, 0x7302d815c0a6, 0x7302b814c086, 0xd2839416a0a9053028c10a025, 0x43a1a6, 0x43e1a6, 0x4461a6, 0x44e1a6, 0x45a1a6, 0x45e1a6, 0x5c02c01540a8, 0x5802a8150088, 0x7402c01540a8, 0x5c02a8150088, 0x7402e01540a8, 0x7402a8150088, 0x5c02c0150088, 0x7402e01600a8]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1984 : ∀ i : Fin 32, (Classical.choose p1221Roots) (1984+i.val) = code1984[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1984 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (1984+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1984 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(cy h [80, 96, 112, 128] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bi h 15 1 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bi h 15 1 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bi h 15 1 2 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bi h 15 1 3 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bi h 15 1 4 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bi h 15 1 5 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 81 [82, 65, 113] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 81 [83, 65, 113] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 81 [85, 65, 113] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 81 [89, 65, 113] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 82 [84, 86, 90] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 82 [84, 86, 66] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 82 [84, 86, 114] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 82 [86, 90, 66] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 82 [86, 90, 114] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 82 [86, 66, 114] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(lo h 82 [81, 84, 90, 66, 114, 18] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bi h 17 1 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bi h 17 1 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bi h 17 1 2 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bi h 17 1 3 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bi h 17 1 4 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bi h 17 1 5 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 83 [84, 87, 91] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 83 [84, 87, 67] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 83 [84, 87, 115] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 83 [84, 91, 67] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 83 [84, 91, 115] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 83 [84, 67, 115] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 83 [87, 91, 67] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 83 [87, 91, 115] (by decide)),by decide,by decide⟩

def code2016 : List Nat := [0x7402c0150088, 0x7402e0150088, 0xd3839c16e0af054028c10e027, 0xd3839c16e0a9054028c10e027, 0xd3839c15e0a9054028c10e027, 0xd3839c16e0af05482a0146027, 0xd382dc15e0a9054028c10e027, 0x5d02e01540a8, 0x7503a01540a8, 0x6002e01600a8, 0x4361a8, 0x4421a8, 0x4461a8, 0x44e1a8, 0x45a1a8, 0x45e1a8, 0x5d02a81500a6, 0x5502a014c08a, 0x7502a81500a6, 0x5d02c81540a8, 0x5902a815008a, 0x7502c81540a8, 0x5d02a815008a, 0x7502e81540a8, 0x7502a815008a, 0x5d02a814c08a, 0x7502e81540a6, 0x7502a814c08a, 0x5d02c815408a, 0x7502e81640aa, 0x7502c815408a, 0x7502e815408a]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2016 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2016+i.val) = code2016[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2016 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2016+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2016 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 83 [87, 67, 115] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 83 [91, 67, 115] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(lo h 83 [81, 87, 91, 67, 115, 19] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(lo h 83 [84, 81, 91, 67, 115, 19] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(lo h 83 [84, 81, 87, 67, 115, 19] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(lo h 83 [84, 81, 87, 91, 115, 19] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(lo h 83 [84, 81, 87, 91, 67, 19] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(cy h [83, 84, 91, 92] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(cy h [83, 84, 115, 116] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(cy h [83, 87, 91, 95] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bi h 18 1 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bi h 18 1 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bi h 18 1 2 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bi h 18 1 3 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bi h 18 1 4 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bi h 18 1 5 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 84 [83, 82, 92] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 84 [83, 82, 68] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 84 [83, 82, 116] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 84 [83, 88, 92] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 84 [83, 88, 68] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 84 [83, 88, 116] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 84 [83, 92, 68] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 84 [83, 92, 116] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 84 [83, 68, 116] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 84 [82, 92, 68] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 84 [82, 92, 116] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 84 [82, 68, 116] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 84 [88, 92, 68] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 84 [88, 92, 116] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 84 [88, 68, 116] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 84 [92, 68, 116] (by decide)),by decide,by decide⟩

def code2048 : List Nat := [0xd483a41720b10550294112029, 0xd483a41720b1055029c112029, 0xd483a41720aa0538294112029, 0xd483a41620aa0538294112029, 0xd483a41720b1055029c14a029, 0xd482e41620aa0538294112029, 0xd483a41720b1055029c14a089, 0x6102e81640aa, 0x7903a81640aa, 0x7d03a81740aa, 0x43a1aa, 0x4421aa, 0x4461aa, 0x44e1aa, 0x45a1aa, 0x45e1aa, 0x5e02c015c0ac, 0x7602c015c0ac, 0x7602f015c0ac, 0xd583ac1760af056028c11602b, 0x4361ac, 0x43e1ac, 0x44a1ac, 0x44e1ac, 0x45a1ac, 0x45e1ac, 0x5902b815802e, 0x5702b014c02e, 0x5f02b815802e, 0x5702b011c02e, 0x7702b815802e, 0x5902b814c02e]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2048 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2048+i.val) = code2048[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2048 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2048+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2048 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(lo h 84 [82, 88, 92, 68, 116, 20] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(lo h 84 [83, 88, 92, 68, 116, 20] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(lo h 84 [83, 82, 92, 68, 116, 20] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(lo h 84 [83, 82, 88, 68, 116, 20] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(lo h 84 [83, 82, 88, 92, 116, 20] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(lo h 84 [83, 82, 88, 92, 68, 20] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(lo h 84 [83, 82, 88, 92, 68, 116] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(cy h [84, 88, 92, 96] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(cy h [84, 88, 116, 120] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(cy h [84, 92, 116, 124] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bi h 19 1 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bi h 19 1 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bi h 19 1 2 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bi h 19 1 3 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bi h 19 1 4 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bi h 19 1 5 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 85 [86, 87, 93] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 85 [86, 87, 117] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 85 [86, 93, 117] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(lo h 85 [87, 81, 93, 69, 117, 21] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bi h 20 1 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bi h 20 1 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bi h 20 1 2 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bi h 20 1 3 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bi h 20 1 4 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bi h 20 1 5 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 86 [85, 88, 22] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 86 [85, 82, 22] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 86 [85, 94, 22] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 86 [85, 70, 22] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 86 [85, 118, 22] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 86 [88, 82, 22] (by decide)),by decide,by decide⟩

def code2080 : List Nat := [0x5f02c815c02e, 0x5902b811c02e, 0x7702c815c02e, 0x5f02b814c02e, 0x57029811c02e, 0x7702b814c02e, 0x5f02b811c02e, 0x7702f815c02e, 0x7702b811c02e, 0xd683b417a0b105702ac14a08d, 0x43a1ae, 0x43e1ae, 0x44a1ae, 0x44e1ae, 0x45a1ae, 0x45e1ae, 0x6002c81600a8, 0x7802c81600a8, 0x5902c0150030, 0x6002c8160090, 0x7803001640b0, 0x6002c8160030, 0x5902c0120030, 0x7802c8160030, 0x6002c01580a8, 0x5802b0150090, 0x7802c01580a8, 0x5802b0150030, 0x6002c0158090, 0x7803001600ac, 0x6002c0158030, 0x7802c0158090]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2080 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2080+i.val) = code2080[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2080 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2080+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2080 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 86 [88, 94, 22] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 86 [88, 70, 22] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 86 [88, 118, 22] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 86 [82, 94, 22] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 86 [82, 70, 22] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 86 [82, 118, 22] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 86 [94, 70, 22] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 86 [94, 118, 22] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 86 [70, 118, 22] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(lo h 86 [85, 88, 82, 94, 70, 118] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bi h 21 1 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bi h 21 1 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bi h 21 1 2 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bi h 21 1 3 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bi h 21 1 4 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bi h 21 1 5 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 87 [88, 83, 95] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 87 [88, 83, 119] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 87 [88, 83, 23] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 87 [88, 95, 71] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 87 [88, 95, 119] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 87 [88, 95, 23] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 87 [88, 71, 23] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 87 [88, 119, 23] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 87 [85, 83, 95] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 87 [85, 83, 71] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 87 [85, 83, 119] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 87 [85, 83, 23] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 87 [85, 95, 71] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 87 [85, 95, 119] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 87 [85, 95, 23] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 87 [85, 71, 119] (by decide)),by decide,by decide⟩

def code2112 : List Nat := [0x5802b0120030, 0x7802c0158030, 0x6002c0150090, 0x7803001600a8, 0x6002c0150030, 0x7802c0150090, 0x5802a0120030, 0x7802c0150030, 0x780300160090, 0x6002c0120030, 0x780300160030, 0x7802c0120030, 0xd783bc17e0b0055829c11e02f, 0xd783bc17e0b1058029c11e02f, 0xd783bc17e0b105802ac11e02f, 0xd783bc1620b0055829c11e02f, 0xd783bc17e0b105802ac14e02f, 0xd782fc1620b0055829c11e02f, 0xd783bc17e0b105802ac14e08f, 0x8003c01800b0, 0x4361b0, 0x4421b0, 0x44a1b0, 0x44e1b0, 0x45a1b0, 0x45e1b0, 0x5902c015c0aa, 0x6102c81600ae, 0x5902c015c092, 0x7902c81600ae, 0x6102c815c0aa, 0x5902b8154092]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2112 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2112+i.val) = code2112[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2112 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2112+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2112 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 87 [85, 71, 23] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 87 [85, 119, 23] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 87 [83, 95, 71] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 87 [83, 95, 119] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 87 [83, 95, 23] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 87 [83, 71, 119] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 87 [83, 71, 23] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 87 [83, 119, 23] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 87 [95, 71, 119] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 87 [95, 71, 23] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 87 [95, 119, 23] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 87 [71, 119, 23] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(lo h 87 [85, 83, 95, 71, 119, 23] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(lo h 87 [88, 83, 95, 71, 119, 23] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(lo h 87 [88, 85, 95, 71, 119, 23] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(lo h 87 [88, 85, 83, 71, 119, 23] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(lo h 87 [88, 85, 83, 95, 119, 23] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(lo h 87 [88, 85, 83, 95, 71, 23] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(lo h 87 [88, 85, 83, 95, 71, 119] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(cy h [87, 95, 119, 127] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bi h 22 1 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bi h 22 1 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bi h 22 1 2 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bi h 22 1 3 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bi h 22 1 4 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bi h 22 1 5 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 88 [87, 86, 84] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 88 [87, 86, 96] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 88 [87, 86, 72] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 88 [87, 86, 120] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 88 [86, 84, 96] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 88 [86, 84, 72] (by decide)),by decide,by decide⟩

def code2144 : List Nat := [0x7902c815c0aa, 0x6102c815c092, 0x7903081640ae, 0x7902c815c092, 0xd883c41820b205782a4122031, 0x43a1b2, 0x44a1b2, 0x44e1b2, 0x45a1b2, 0x45e1b2, 0x5e02e016c0b4, 0x7a02e016c0b4, 0x5c02d8168034, 0x7a02f016c0b4, 0x5e02d8168034, 0x7a02d8168034, 0x7a02f01700b4, 0x5e02e0168034, 0x7a02e0168034, 0x7a02f0168034, 0xd983cc1760b705a028c126033, 0xd983cc1760b505a028c126033, 0xd983cc16e0b505a028c126033, 0xd982ec16e0b505a028c126033, 0xd983cc1760b705a82d0146093, 0x5d02e016c0b4, 0x4361b4, 0x43e1b4, 0x4461b4, 0x4521b4, 0x45a1b4, 0x45e1b4]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2144 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2144+i.val) = code2144[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2144 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2144+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2144 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 88 [86, 84, 120] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 88 [86, 96, 72] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 88 [86, 96, 120] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 88 [86, 72, 120] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(lo h 88 [87, 84, 96, 72, 120, 24] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bi h 23 1 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bi h 23 1 2 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(bi h 23 1 3 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(bi h 23 1 4 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(bi h 23 1 5 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 89 [90, 91, 93] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 89 [90, 91, 121] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 89 [90, 91, 25] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 89 [90, 93, 121] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 89 [90, 93, 25] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 89 [90, 121, 25] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 89 [91, 93, 121] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 89 [91, 93, 25] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 89 [91, 121, 25] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 89 [93, 121, 25] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(lo h 89 [91, 93, 81, 73, 121, 25] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(lo h 89 [90, 93, 81, 73, 121, 25] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(lo h 89 [90, 91, 81, 73, 121, 25] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(lo h 89 [90, 91, 93, 81, 73, 25] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(lo h 89 [90, 91, 93, 81, 73, 121] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(cy h [89, 90, 91, 92] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bi h 24 1 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bi h 24 1 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bi h 24 1 2 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 24 1 3 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bi h 24 1 4 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bi h 24 1 5 (by decide)),by decide,by decide⟩

def code2176 : List Nat := [0x5f02e816c0b4, 0x5d02d81680a6, 0x5d02d8168096, 0x7b02e816c0b4, 0x5d02d8168036, 0x5f02d8168096, 0x7b02f816c0b4, 0x5f02d8168036, 0x5b02d014c096, 0x7b02d81680a6, 0x5b02d014c036, 0x7b02d8168096, 0x5b02d012c036, 0x7b02d8168036, 0x5f02e816c096, 0x7b02f81740b6, 0x5f02e816c036, 0x5d02d814c096, 0x7b02e816c0a6, 0x5d02d814c036, 0x7b02e816c096, 0x5d02d812c036, 0x7b02e816c036, 0x7b02f816c096, 0x5f02d812c036, 0x7b02f816c036, 0x7b02d814c096, 0x5b029812c036, 0x7b02d814c036, 0x7b02d812c036, 0xda83d417a0b905b029412a035, 0xda83d417a0b6059829412a035]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2176 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2176+i.val) = code2176[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2176 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2176+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2176 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 90 [89, 92, 94] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 90 [89, 92, 82] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 90 [89, 92, 74] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 90 [89, 92, 122] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 90 [89, 92, 26] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 90 [89, 94, 74] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 90 [89, 94, 122] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 90 [89, 94, 26] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 90 [89, 82, 74] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 90 [89, 82, 122] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 90 [89, 82, 26] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 90 [89, 74, 122] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 90 [89, 74, 26] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 90 [89, 122, 26] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 90 [92, 94, 74] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 90 [92, 94, 122] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 90 [92, 94, 26] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 90 [92, 82, 74] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 90 [92, 82, 122] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 90 [92, 82, 26] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 90 [92, 74, 122] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 90 [92, 74, 26] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 90 [92, 122, 26] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 90 [94, 74, 122] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 90 [94, 74, 26] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 90 [94, 122, 26] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 90 [82, 74, 122] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 90 [82, 74, 26] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 90 [82, 122, 26] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 90 [74, 122, 26] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(lo h 90 [92, 94, 82, 74, 122, 26] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(lo h 90 [89, 94, 82, 74, 122, 26] (by decide)),by decide,by decide⟩

def code2208 : List Nat := [0xda83d41720b6059829412a035, 0xda83d417a0b905b02cc12a035, 0xda83d417a0b905b02cc14a035, 0xda82f41720b6059829412a035, 0xda83d417a0b905b02cc14a095, 0x7d03d81740b6, 0x43a1b6, 0x43e1b6, 0x4461b6, 0x4521b6, 0x45a1b6, 0x45e1b6, 0x6002e81700b4, 0x5d02e01680a8, 0x5d02e0168098, 0x7c02e81700b4, 0x5d02e0168038, 0x6002e8170098, 0x7c03001740b8, 0x6002e8170038, 0x5d02e0150098, 0x7c02e81700a8, 0x5d02e0150038, 0x7c02e8170098, 0x5d02e0130038, 0x7c02e8170038, 0x6002e01680a8, 0x6002e0168098, 0x7c03001700b4, 0x6002e0168038, 0x5c02d0150098, 0x7c02e01680a8]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2208 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2208+i.val) = code2208[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2208 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2208+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2208 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(lo h 90 [89, 92, 82, 74, 122, 26] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(lo h 90 [89, 92, 94, 74, 122, 26] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(lo h 90 [89, 92, 94, 82, 122, 26] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(lo h 90 [89, 92, 94, 82, 74, 26] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(lo h 90 [89, 92, 94, 82, 74, 122] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(cy h [90, 92, 122, 124] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bi h 25 1 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(bi h 25 1 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(bi h 25 1 2 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(bi h 25 1 3 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bi h 25 1 4 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bi h 25 1 5 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 91 [92, 89, 95] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 91 [92, 89, 83] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 91 [92, 89, 75] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 91 [92, 89, 123] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 91 [92, 89, 27] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 91 [92, 95, 75] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 91 [92, 95, 123] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 91 [92, 95, 27] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 91 [92, 83, 75] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 91 [92, 83, 123] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 91 [92, 83, 27] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 91 [92, 75, 123] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 91 [92, 75, 27] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 91 [92, 123, 27] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 91 [89, 95, 83] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 91 [89, 95, 75] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 91 [89, 95, 123] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 91 [89, 95, 27] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 91 [89, 83, 75] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 91 [89, 83, 123] (by decide)),by decide,by decide⟩

def code2240 : List Nat := [0x5c02d0150038, 0x7c02e0168098, 0x5c02d0130038, 0x7c02e0168038, 0x6002e0150098, 0x7c03001700a8, 0x6002e0150038, 0x7c0300170098, 0x6002e0130038, 0x7c0300170038, 0x7c02e0150098, 0x5c02a0130038, 0x7c02e0150038, 0x7c02e0130038, 0xdb83dc17e0b8059829c12e037, 0xdb83dc17e0b905c029c12e037, 0xdb83dc1720b8059829c12e037, 0xdb83dc17e0b905c02cc12e037, 0xdb83dc17e0b905c02cc14e037, 0xdb82fc1720b8059829c12e037, 0xdb83dc17e0b905c02cc14e097, 0x6103001740b8, 0x7d03e01740b8, 0x8003e01800b8, 0x4361b8, 0x4421b8, 0x4461b8, 0x4521b8, 0x45a1b8, 0x45e1b8, 0x6102e81700b6, 0x5d02e016c0aa]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2240 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2240+i.val) = code2240[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2240 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2240+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2240 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 91 [89, 83, 27] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 91 [89, 75, 123] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 91 [89, 75, 27] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 91 [89, 123, 27] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 91 [95, 83, 75] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 91 [95, 83, 123] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 91 [95, 83, 27] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 91 [95, 75, 123] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 91 [95, 75, 27] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 91 [95, 123, 27] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 91 [83, 75, 123] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 91 [83, 75, 27] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 91 [83, 123, 27] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 91 [75, 123, 27] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(lo h 91 [89, 95, 83, 75, 123, 27] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(lo h 91 [92, 95, 83, 75, 123, 27] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(lo h 91 [92, 89, 83, 75, 123, 27] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(lo h 91 [92, 89, 95, 75, 123, 27] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(lo h 91 [92, 89, 95, 83, 123, 27] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(lo h 91 [92, 89, 95, 83, 75, 27] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(lo h 91 [92, 89, 95, 83, 75, 123] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(cy h [91, 92, 95, 96] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(cy h [91, 92, 123, 124] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(cy h [91, 95, 123, 127] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bi h 26 1 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bi h 26 1 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bi h 26 1 2 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bi h 26 1 3 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bi h 26 1 4 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 26 1 5 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 92 [91, 90, 96] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 92 [91, 90, 84] (by decide)),by decide,by decide⟩

def code2272 : List Nat := [0x5d02e016c09a, 0x7d02e81700b6, 0x6102e81700aa, 0x6102e817009a, 0x7d03081740b8, 0x5d02e015409a, 0x7d02e81700aa, 0x7d02e817009a, 0x6102e816c0aa, 0x6102e816c09a, 0x7d03081740b6, 0x5d02d815409a, 0x7d02e816c0aa, 0x7d02e816c09a, 0x6102e815409a, 0x7d03081740aa, 0x7d030817409a, 0x7d02e815409a, 0xdc83e41820ba05a82a4132039, 0xdc83e41820ba05b82a4132039, 0xdc83e41740b705a82a4132039, 0xdc83e41820ba05b82d4132039, 0xdc83e41820ba05b82d4152039, 0xdc83041740b705a82a4132039, 0x8103e81840ba, 0x43a1ba, 0x4421ba, 0x4461ba, 0x4521ba, 0x45a1ba, 0x45e1ba, 0x6002f817809c]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2272 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2272+i.val) = code2272[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2272 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2272+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2272 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 92 [91, 90, 76] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 92 [91, 90, 124] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 92 [91, 96, 84] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 92 [91, 96, 76] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 92 [91, 96, 124] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 92 [91, 84, 76] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 92 [91, 84, 124] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 92 [91, 76, 124] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 92 [90, 96, 84] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 92 [90, 96, 76] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 92 [90, 96, 124] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 92 [90, 84, 76] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 92 [90, 84, 124] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 92 [90, 76, 124] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 92 [96, 84, 76] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 92 [96, 84, 124] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 92 [96, 76, 124] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 92 [84, 76, 124] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(lo h 92 [90, 96, 84, 76, 124, 28] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(lo h 92 [91, 96, 84, 76, 124, 28] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(lo h 92 [91, 90, 84, 76, 124, 28] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(lo h 92 [91, 90, 96, 76, 124, 28] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(lo h 92 [91, 90, 96, 84, 124, 28] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(lo h 92 [91, 90, 96, 84, 76, 28] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(cy h [92, 96, 124, 128] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bi h 27 1 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bi h 27 1 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bi h 27 1 2 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bi h 27 1 3 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 27 1 4 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bi h 27 1 5 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 93 [94, 95, 77] (by decide)),by decide,by decide⟩

def code2304 : List Nat := [0x5f02f016809c, 0x7e02f817809c, 0x6002f016809c, 0x6002f015809c, 0x7e030017809c, 0x5e02d015809c, 0x7e02f016809c, 0x7e02f015809c, 0xdd83ec17e0bd05e02cc15603b, 0x4361bc, 0x43e1bc, 0x44a1bc, 0x4521bc, 0x45a1bc, 0x45e1bc, 0x6102f81780ae, 0x5f02f016c0ae, 0x7f02f81780ae, 0x6102f816c0ae, 0x6102f815c09e, 0x7f030817c0ae, 0x5f02d815c09e, 0x7f02f816c0ae, 0x7f02f815c09e, 0xde83f41820be05d82d413a03d, 0x43a1be, 0x44a1be, 0x4521be, 0x45a1be, 0x6103001780b8, 0x6103001780b0, 0x8003081800bc]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2304 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2304+i.val) = code2304[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2304 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2304+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2304 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 93 [94, 89, 77] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 93 [94, 77, 125] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 93 [95, 89, 77] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 93 [95, 85, 77] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 93 [95, 77, 125] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 93 [89, 85, 77] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 93 [89, 77, 125] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 93 [85, 77, 125] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(lo h 93 [94, 95, 89, 85, 125, 29] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(bi h 28 1 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bi h 28 1 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bi h 28 1 2 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bi h 28 1 3 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bi h 28 1 4 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bi h 28 1 5 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 94 [93, 96, 86] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 94 [93, 90, 86] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 94 [93, 86, 126] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 94 [96, 90, 86] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 94 [96, 86, 78] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 94 [96, 86, 126] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 94 [90, 86, 78] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 94 [90, 86, 126] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 94 [86, 78, 126] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(lo h 94 [93, 96, 90, 78, 126, 30] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bi h 29 1 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bi h 29 1 2 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bi h 29 1 3 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bi h 29 1 4 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 95 [96, 93, 91] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 95 [96, 93, 87] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 95 [96, 93, 127] (by decide)),by decide,by decide⟩

def code2336 : List Nat := [0x6103001700b0, 0x6103001700a0, 0x8003081800b8, 0x6103001600a0, 0x8003081800b0, 0x8003081800a0, 0x6002f01700b0, 0x8003001780b8, 0x8003001780b0, 0x6002e01600a0, 0x8003001700b0, 0x8003001700a0, 0x8003001600a0, 0xdf83fc1800bb05b82bc13e03f, 0xdf83fc1820c005b82bc13e03f, 0xdf83fc1820c005d82bc13e03f, 0xdf83fc1820c005d82dc13e03f, 0xdf83fc1820c005d82dc15e03f, 0xdf83041800bb05b82bc13e03f, 0x8104001840c0, 0x4361c0, 0x4421c0, 0x44a1c0, 0x4521c0, 0x45a1c0, 0x45e1c0, 0x61030017c0ba, 0x61030017c0a2, 0x8103081800be, 0x6103001740b2, 0x6103001740a2, 0x8103081800ba]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2336 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2336+i.val) = code2336[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2336 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2336+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2336 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 95 [96, 91, 87] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 95 [96, 91, 79] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 95 [96, 91, 127] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 95 [96, 87, 79] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 95 [96, 87, 127] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 95 [96, 79, 127] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 95 [93, 91, 87] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 95 [93, 91, 127] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 95 [93, 87, 127] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 95 [91, 87, 79] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 95 [91, 87, 127] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 95 [91, 79, 127] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 95 [87, 79, 127] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(lo h 95 [93, 91, 87, 79, 127, 31] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(lo h 95 [96, 91, 87, 79, 127, 31] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(lo h 95 [96, 93, 87, 79, 127, 31] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(lo h 95 [96, 93, 91, 79, 127, 31] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(lo h 95 [96, 93, 91, 87, 127, 31] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(lo h 95 [96, 93, 91, 87, 79, 31] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(cy h [95, 96, 127, 128] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bi h 30 1 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bi h 30 1 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bi h 30 1 2 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bi h 30 1 3 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bi h 30 1 4 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bi h 30 1 5 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 96 [95, 94, 92] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 96 [95, 94, 80] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 96 [95, 94, 128] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 96 [95, 92, 88] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 96 [95, 92, 80] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 96 [95, 92, 128] (by decide)),by decide,by decide⟩

def code2368 : List Nat := [0x6103001640a2, 0x8103081800b2, 0x8103081800a2, 0x6102f81740a2, 0x81030817c0ba, 0x81030817c0a2, 0x6102e81640a2, 0x8103081740b2, 0x8103081740a2, 0x8103081640a2, 0xe084041840bd05c82c4142041, 0xe084041840bf05c82c4142041, 0xe084041840bf05e82c4142041, 0xe084041840bf05e82e4142041, 0xe084041840bf05e82e4162041, 0xe0830817e0bd05c82c4142041, 0x43a1c2, 0x4421c2, 0x44a1c2, 0x4521c2, 0x45a1c2, 0x45e1c2, 0x464230, 0x720318188084, 0x720320188084, 0x720330188084, 0x720350188084, 0x6b03381940c6, 0x7303381940c6, 0x67032818c086, 0x7303581940c6, 0x6b032818c086]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2368 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2368+i.val) = code2368[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2368 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2368+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2368 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 96 [95, 88, 80] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 96 [95, 88, 128] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 96 [95, 80, 128] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 96 [94, 92, 80] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 96 [94, 92, 128] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 96 [94, 80, 128] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 96 [92, 88, 80] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 96 [92, 88, 128] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 96 [92, 80, 128] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 96 [88, 80, 128] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(lo h 96 [94, 92, 88, 80, 128, 32] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(lo h 96 [95, 92, 88, 80, 128, 32] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(lo h 96 [95, 94, 88, 80, 128, 32] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(lo h 96 [95, 94, 92, 80, 128, 32] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(lo h 96 [95, 94, 92, 88, 128, 32] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(lo h 96 [95, 94, 92, 88, 80, 32] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bi h 31 1 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(bi h 31 1 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bi h 31 1 2 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bi h 31 1 3 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bi h 31 1 4 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bi h 31 1 5 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(co h 11 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 97 [98, 113, 65] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 97 [99, 113, 65] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 97 [101, 113, 65] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 97 [105, 113, 65] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 98 [100, 102, 106] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 98 [100, 102, 114] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 98 [100, 102, 66] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 98 [100, 106, 114] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 98 [100, 106, 66] (by decide)),by decide,by decide⟩

def code2400 : List Nat := [0x73032818c086, 0x73035819c0c6, 0x6b033818c086, 0x73033818c086, 0x73035818c086, 0xe283941aa0cd063030c10a045, 0xe283941aa0c9063030c10a045, 0xe2839419a0c9063030c10a045, 0xe2835419a0c9063030c10a045, 0xe283941aa0cd0648318186045, 0x6903381940c6, 0x6d03581940c6, 0x6f035819c0c6, 0x7b03981ac0c6, 0x43a1c6, 0x43e1c6, 0x4461c6, 0x44e1c6, 0x4561c6, 0x4621c6, 0x6c03401940c8, 0x7403401940c8, 0x680328190088, 0x7403601940c8, 0x6c0328190088, 0x740328190088, 0x7403601a00c8, 0x6c0340190088, 0x740340190088, 0x740360190088, 0xe3839c1ae0cf064030c10e047, 0xe3839c1ae0c9064030c10e047]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2400 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2400+i.val) = code2400[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2400 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2400+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2400 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 98 [100, 114, 66] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 98 [102, 106, 114] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 98 [102, 106, 66] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 98 [102, 114, 66] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 98 [106, 114, 66] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(lo h 98 [97, 102, 106, 114, 66, 34] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(lo h 98 [97, 100, 106, 114, 66, 34] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(lo h 98 [97, 100, 102, 114, 66, 34] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(lo h 98 [97, 100, 102, 106, 66, 34] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(lo h 98 [97, 100, 102, 106, 114, 34] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(cy h [98, 100, 102, 104] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(cy h [98, 100, 106, 108] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(cy h [98, 102, 106, 110] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(cy h [98, 106, 114, 122] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bi h 33 1 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bi h 33 1 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bi h 33 1 2 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(bi h 33 1 3 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bi h 33 1 4 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bi h 33 1 5 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 99 [100, 103, 107] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 99 [100, 103, 115] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 99 [100, 103, 67] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 99 [100, 107, 115] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 99 [100, 107, 67] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 99 [100, 115, 67] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 99 [103, 107, 115] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 99 [103, 107, 67] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 99 [103, 115, 67] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 99 [107, 115, 67] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(lo h 99 [97, 103, 107, 115, 67, 35] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(lo h 99 [100, 97, 107, 115, 67, 35] (by decide)),by decide,by decide⟩

def code2432 : List Nat := [0xe3839c19e0c9064030c10e047, 0xe3835c19e0c9064030c10e047, 0xe3839c1ae0cf0648320186047, 0x6903401940c8, 0x6d03601940c8, 0x7003601a00c8, 0x4361c8, 0x4421c8, 0x4461c8, 0x44e1c8, 0x4561c8, 0x4621c8, 0x6903281900c6, 0x6d03281900c6, 0x7503281900c6, 0x65032018c08a, 0x6d03481940c8, 0x7503481940c8, 0x69032819008a, 0x7503681940c8, 0x6d032819008a, 0x75032819008a, 0x6d03481940c6, 0x7503481940c6, 0x69032818c08a, 0x7503681940c6, 0x6d032818c08a, 0x75032818c08a, 0x7503681a40ca, 0x6d034819408a, 0x75034819408a, 0x75036819408a]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2432 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2432+i.val) = code2432[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2432 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2432+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2432 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(lo h 99 [100, 97, 103, 115, 67, 35] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(lo h 99 [100, 97, 103, 107, 67, 35] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(lo h 99 [100, 97, 103, 107, 115, 35] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(cy h [99, 100, 103, 104] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(cy h [99, 100, 107, 108] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(cy h [99, 103, 107, 111] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bi h 34 1 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(bi h 34 1 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(bi h 34 1 2 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(bi h 34 1 3 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bi h 34 1 4 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bi h 34 1 5 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 100 [99, 98, 104] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 100 [99, 98, 108] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 100 [99, 98, 116] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 100 [99, 98, 68] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 100 [99, 104, 108] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 100 [99, 104, 116] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 100 [99, 104, 68] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 100 [99, 108, 116] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 100 [99, 108, 68] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 100 [99, 116, 68] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 100 [98, 104, 108] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 100 [98, 104, 116] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 100 [98, 104, 68] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 100 [98, 108, 116] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 100 [98, 108, 68] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 100 [98, 116, 68] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 100 [104, 108, 116] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 100 [104, 108, 68] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 100 [104, 116, 68] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 100 [108, 116, 68] (by decide)),by decide,by decide⟩

def code2464 : List Nat := [0xe483a41b20d10650314112049, 0xe483a41b20d1065031c112049, 0xe483a41b20ca0638314112049, 0xe483a41a20ca0638314112049, 0xe483641a20ca0638314112049, 0xe483a41b20d1065031c18a049, 0x7103681a40ca, 0x7903a81a40ca, 0x7d03a81b40ca, 0x43a1ca, 0x4421ca, 0x4461ca, 0x44e1ca, 0x4561ca, 0x4621ca, 0x6e034019c0cc, 0x76034019c0cc, 0x76037019c0cc, 0x7603701a00cc, 0xe583ac1b60cf066030c11604b, 0xe583ac1b60cd066030c11604b, 0xe583ac19e0cd066030c11604b, 0xe5836c19e0cd066030c11604b, 0x69034019c0cc, 0x7003701a00cc, 0x4361cc, 0x43e1cc, 0x44a1cc, 0x44e1cc, 0x4561cc, 0x4621cc, 0x6903381980c6]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2464 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2464+i.val) = code2464[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2464 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2464+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2464 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(lo h 100 [98, 104, 108, 116, 68, 36] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(lo h 100 [99, 104, 108, 116, 68, 36] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(lo h 100 [99, 98, 108, 116, 68, 36] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(lo h 100 [99, 98, 104, 116, 68, 36] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(lo h 100 [99, 98, 104, 108, 68, 36] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(lo h 100 [99, 98, 104, 108, 116, 36] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(cy h [100, 104, 108, 112] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(cy h [100, 104, 116, 120] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(cy h [100, 108, 116, 124] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(bi h 35 1 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bi h 35 1 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bi h 35 1 2 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bi h 35 1 3 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bi h 35 1 4 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bi h 35 1 5 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 101 [102, 103, 109] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 101 [102, 103, 117] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 101 [102, 109, 117] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 101 [103, 109, 117] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(lo h 101 [103, 97, 109, 117, 69, 37] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(lo h 101 [102, 97, 109, 117, 69, 37] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(lo h 101 [102, 103, 97, 117, 69, 37] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(lo h 101 [102, 103, 97, 109, 69, 37] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(cy h [101, 102, 103, 104] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(cy h [101, 103, 109, 111] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bi h 36 1 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bi h 36 1 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bi h 36 1 2 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bi h 36 1 3 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 36 1 4 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bi h 36 1 5 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 102 [101, 104, 98] (by decide)),by decide,by decide⟩

def code2496 : List Nat := [0x6f034819c0cc, 0x69033819808e, 0x6f03381980c6, 0x7703381980c6, 0x67033018c08e, 0x77037819c0cc, 0x6f033819808e, 0x6f034819c0c6, 0x77034819c0c6, 0x69033818c08e, 0x7703781a40ce, 0x6f034819c08e, 0x77037819c0c6, 0x6f033818c08e, 0xe683b41ba0d1067031411a04d, 0xe683b41ba0ce065831411a04d, 0xe683b41ba0d1067032c11a04d, 0xe683b41a20ce065831411a04d, 0xe683741a20ce065831411a04d, 0xe683b41ba0d1067032c18a04d, 0x7103781a40ce, 0x43a1ce, 0x43e1ce, 0x44a1ce, 0x44e1ce, 0x4561ce, 0x4621ce, 0x6903401980c8, 0x7003481a00cc, 0x7803481a00cc, 0x690340198090, 0x7003481a00c8]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2496 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2496+i.val) = code2496[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2496 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2496+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2496 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 102 [101, 104, 110] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 102 [101, 104, 70] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 102 [101, 98, 110] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 102 [101, 98, 118] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 102 [101, 98, 70] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 102 [101, 110, 118] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 102 [101, 110, 70] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 102 [104, 98, 110] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 102 [104, 98, 118] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 102 [104, 98, 70] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 102 [104, 110, 118] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 102 [104, 110, 70] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 102 [98, 110, 118] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 102 [98, 110, 70] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(lo h 102 [104, 98, 110, 118, 70, 38] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(lo h 102 [101, 98, 110, 118, 70, 38] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(lo h 102 [101, 104, 110, 118, 70, 38] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(lo h 102 [101, 104, 98, 118, 70, 38] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(lo h 102 [101, 104, 98, 110, 70, 38] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(lo h 102 [101, 104, 98, 110, 118, 38] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(cy h [102, 104, 110, 112] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bi h 37 1 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bi h 37 1 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bi h 37 1 2 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bi h 37 1 3 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bi h 37 1 4 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bi h 37 1 5 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 103 [104, 101, 99] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 103 [104, 101, 111] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 103 [104, 101, 119] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 103 [104, 101, 71] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 103 [104, 99, 111] (by decide)),by decide,by decide⟩

def code2528 : List Nat := [0x7803481a00c8, 0x690340190090, 0x7803801a40d0, 0x7003481a0090, 0x7803481a0090, 0x7003401980c8, 0x7803401980c8, 0x680330190090, 0x7803801a00cc, 0x700340198090, 0x780340198090, 0x7803801a00c8, 0x700340190090, 0x780340190090, 0x7803801a0090, 0xe783bc1be0d0065831c11e04f, 0xe783bc1be0d1068031c11e04f, 0xe783bc1be0d1068032c11e04f, 0xe783bc1a20d0065831c11e04f, 0xe7837c1a20d0065831c11e04f, 0xe783bc1be0d1068032c18e04f, 0x7103801a40d0, 0x7903c01a40d0, 0x8003c01c00d0, 0x4361d0, 0x4421d0, 0x44a1d0, 0x44e1d0, 0x4561d0, 0x4621d0, 0x69034019c0ca, 0x7103481a00ce]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2528 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2528+i.val) = code2528[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2528 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2528+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2528 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 103 [104, 99, 119] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 103 [104, 99, 71] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 103 [104, 111, 119] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 103 [104, 111, 71] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 103 [104, 119, 71] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 103 [101, 99, 111] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 103 [101, 99, 119] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 103 [101, 99, 71] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 103 [101, 111, 119] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 103 [101, 111, 71] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 103 [101, 119, 71] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 103 [99, 111, 119] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 103 [99, 111, 71] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 103 [99, 119, 71] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 103 [111, 119, 71] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(lo h 103 [101, 99, 111, 119, 71, 39] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(lo h 103 [104, 99, 111, 119, 71, 39] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(lo h 103 [104, 101, 111, 119, 71, 39] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(lo h 103 [104, 101, 99, 119, 71, 39] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(lo h 103 [104, 101, 99, 111, 71, 39] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(lo h 103 [104, 101, 99, 111, 119, 39] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(cy h [103, 104, 111, 112] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(cy h [103, 104, 119, 120] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(cy h [103, 111, 119, 127] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bi h 38 1 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bi h 38 1 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bi h 38 1 2 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bi h 38 1 3 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bi h 38 1 4 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 38 1 5 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 104 [103, 102, 100] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 104 [103, 102, 112] (by decide)),by decide,by decide⟩

def code2560 : List Nat := [0x7903481a00ce, 0x69034019c092, 0x7103481a00ca, 0x7903481a00ca, 0x690340194092, 0x7903881a40d0, 0x7103481a0092, 0x7903481a0092, 0x71034819c0ca, 0x79034819c0ca, 0x690338194092, 0x7903881a40ce, 0x71034819c092, 0x79034819c092, 0x7903881a40ca, 0x710348194092, 0x790348194092, 0x7903881a4092, 0xe883c41c20d20668324122051, 0xe883c41c20d20678324122051, 0xe883c41c20d20678334122051, 0xe883c41a40cf0668324122051, 0xe883841a40cf0668324122051, 0xe883c41c20d20678334192051, 0x8103c81c40d2, 0x43a1d2, 0x4421d2, 0x44a1d2, 0x44e1d2, 0x4561d2, 0x4621d2, 0x6e03601ac0d4]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2560 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2560+i.val) = code2560[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2560 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2560+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2560 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 104 [103, 102, 120] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 104 [103, 102, 72] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 104 [103, 100, 112] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 104 [103, 100, 120] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 104 [103, 100, 72] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 104 [103, 112, 120] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 104 [103, 112, 72] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 104 [103, 120, 72] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 104 [102, 100, 112] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 104 [102, 100, 120] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 104 [102, 100, 72] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 104 [102, 112, 120] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 104 [102, 112, 72] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 104 [102, 120, 72] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 104 [100, 112, 120] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 104 [100, 112, 72] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 104 [100, 120, 72] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 104 [112, 120, 72] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(lo h 104 [102, 100, 112, 120, 72, 40] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(lo h 104 [103, 100, 112, 120, 72, 40] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(lo h 104 [103, 102, 112, 120, 72, 40] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(lo h 104 [103, 102, 100, 120, 72, 40] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(lo h 104 [103, 102, 100, 112, 72, 40] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(lo h 104 [103, 102, 100, 112, 120, 40] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(cy h [104, 112, 120, 128] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bi h 39 1 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bi h 39 1 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bi h 39 1 2 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bi h 39 1 3 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 39 1 4 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bi h 39 1 5 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 105 [106, 107, 109] (by decide)),by decide,by decide⟩

def code2592 : List Nat := [0x7a03601ac0d4, 0x7a03701ac0d4, 0x7a03701b00d4, 0xe983cc1b60d706a030c126053, 0xe983cc1b60d506a030c126053, 0xe983cc1ae0d506a030c126053, 0xe9836c1ae0d506a030c126053, 0xe983cc1b60d706a8350186093, 0x6d03601ac0d4, 0x6f03701ac0d4, 0x4361d4, 0x43e1d4, 0x4461d4, 0x4521d4, 0x4561d4, 0x4621d4, 0x6f03681ac0d4, 0x6d03581a80c6, 0x7b03681ac0d4, 0x6d03581a8096, 0x6d03581a8056, 0x6f03581a80c6, 0x7b03781ac0d4, 0x6f03581a8096, 0x6f03581a8056, 0x7b03581a80c6, 0x6b035018c096, 0x6b035018c056, 0x7b03581a8096, 0x7b03581a8056, 0x6b035012c056, 0x6f03681ac0c6]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2592 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2592+i.val) = code2592[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2592 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2592+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2592 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 105 [106, 107, 121] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 105 [106, 109, 121] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 105 [107, 109, 121] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(lo h 105 [107, 109, 97, 121, 73, 41] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(lo h 105 [106, 109, 97, 121, 73, 41] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(lo h 105 [106, 107, 97, 121, 73, 41] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(lo h 105 [106, 107, 109, 97, 73, 41] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(lo h 105 [106, 107, 109, 97, 121, 73] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(cy h [105, 106, 107, 108] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(cy h [105, 106, 109, 110] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bi h 40 1 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bi h 40 1 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bi h 40 1 2 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bi h 40 1 3 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bi h 40 1 4 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bi h 40 1 5 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 106 [105, 108, 110] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 106 [105, 108, 98] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 106 [105, 108, 122] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 106 [105, 108, 74] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 106 [105, 108, 42] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 106 [105, 110, 98] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 106 [105, 110, 122] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 106 [105, 110, 74] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 106 [105, 110, 42] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 106 [105, 98, 122] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 106 [105, 98, 74] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 106 [105, 98, 42] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 106 [105, 122, 74] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 106 [105, 122, 42] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 106 [105, 74, 42] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 106 [108, 110, 98] (by decide)),by decide,by decide⟩

def code2624 : List Nat := [0x7b03781b40d6, 0x6f03681ac096, 0x6f03681ac056, 0x7b03681ac0c6, 0x6d035818c096, 0x6d035818c056, 0x7b03681ac096, 0x7b03681ac056, 0x6d035812c056, 0x7b03781ac0c6, 0x6f035818c096, 0x6f035818c056, 0x7b03781ac096, 0x7b03781ac056, 0x6f035812c056, 0x7b035818c096, 0x7b035818c056, 0x6b031812c056, 0x7b035812c056, 0xea83d41ba0d906b031412a055, 0xea83d41ba0d6069831412a055, 0xea83d41b20d6069831412a055, 0xea83d41ba0d906b034c12a055, 0xea83741b20d6069831412a055, 0xea83d41ba0d906b034c18a055, 0xea83d41ba0d906b034c18a095, 0x7103781b40d6, 0x7d03d81b40d6, 0x7f03d81bc0d6, 0x43a1d6, 0x43e1d6, 0x4461d6]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2624 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2624+i.val) = code2624[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2624 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2624+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2624 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 106 [108, 110, 122] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 106 [108, 110, 74] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 106 [108, 110, 42] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 106 [108, 98, 122] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 106 [108, 98, 74] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 106 [108, 98, 42] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 106 [108, 122, 74] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 106 [108, 122, 42] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 106 [108, 74, 42] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 106 [110, 98, 122] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 106 [110, 98, 74] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 106 [110, 98, 42] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 106 [110, 122, 74] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 106 [110, 122, 42] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 106 [110, 74, 42] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 106 [98, 122, 74] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 106 [98, 122, 42] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 106 [98, 74, 42] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 106 [122, 74, 42] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(lo h 106 [108, 110, 98, 122, 74, 42] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(lo h 106 [105, 110, 98, 122, 74, 42] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(lo h 106 [105, 108, 98, 122, 74, 42] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(lo h 106 [105, 108, 110, 122, 74, 42] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(lo h 106 [105, 108, 110, 98, 74, 42] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(lo h 106 [105, 108, 110, 98, 122, 42] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(lo h 106 [105, 108, 110, 98, 122, 74] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(cy h [106, 108, 110, 112] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(cy h [106, 108, 122, 124] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(cy h [106, 110, 122, 126] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 41 1 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bi h 41 1 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bi h 41 1 2 (by decide)),by decide,by decide⟩

def code2656 : List Nat := [0x4521d6, 0x4561d6, 0x4621d6, 0x7003681b00d4, 0x7c03681b00d4, 0x6d03601a8098, 0x6d03601a8058, 0x7003681b0098, 0x7003681b0058, 0x7c03681b00c8, 0x6d0360190098, 0x6d0360190058, 0x7c03681b0098, 0x7c03681b0058, 0x6d0360130058, 0x7003601a80c8, 0x7c03801b00d4, 0x7003601a8098, 0x7003601a8058, 0x7c03601a80c8, 0x6c0350190098, 0x6c0350190058, 0x7c03601a8098, 0x7c03601a8058, 0x6c0350130058, 0x7c03801b00c8, 0x700360190098, 0x700360190058, 0x7c03801b0098, 0x7c03801b0058, 0x700360130058, 0x7c0360190098]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2656 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2656+i.val) = code2656[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2656 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2656+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2656 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bi h 41 1 3 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bi h 41 1 4 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bi h 41 1 5 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 107 [108, 105, 111] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 107 [108, 105, 123] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 107 [108, 105, 75] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 107 [108, 105, 43] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 107 [108, 111, 75] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 107 [108, 111, 43] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 107 [108, 99, 123] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 107 [108, 99, 75] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 107 [108, 99, 43] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 107 [108, 123, 75] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 107 [108, 123, 43] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 107 [108, 75, 43] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 107 [105, 111, 99] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 107 [105, 111, 123] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 107 [105, 111, 75] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 107 [105, 111, 43] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 107 [105, 99, 123] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 107 [105, 99, 75] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 107 [105, 99, 43] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 107 [105, 123, 75] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 107 [105, 123, 43] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 107 [105, 75, 43] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 107 [111, 99, 123] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 107 [111, 99, 75] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 107 [111, 99, 43] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 107 [111, 123, 75] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 107 [111, 123, 43] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 107 [111, 75, 43] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 107 [99, 123, 75] (by decide)),by decide,by decide⟩

def code2688 : List Nat := [0x7c0360190058, 0x6c0320130058, 0x7c0360130058, 0xeb83dc1be0d8069831c12e057, 0xeb83dc1be0d906c031c12e057, 0xeb83dc1b20d8069831c12e057, 0xeb83dc1be0d906c034c12e057, 0xeb837c1b20d8069831c12e057, 0xeb83dc1be0d906c034c18e057, 0xeb83dc1be0d906c034c18e097, 0x7103801b40d8, 0x7d03e01b40d8, 0x8003e01c00d8, 0x4361d8, 0x4421d8, 0x4461d8, 0x4521d8, 0x4561d8, 0x4621d8, 0x7103681b00d6, 0x6d03601ac0ca, 0x7d03681b00d6, 0x6d03601ac09a, 0x7103681b00ca, 0x7d03881b40d8, 0x7103681b009a, 0x7103681b005a, 0x7d03681b00ca, 0x6d036019409a, 0x7d03681b009a, 0x7d03681b005a, 0x7103681ac0ca]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2688 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2688+i.val) = code2688[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2688 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2688+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2688 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 107 [99, 123, 43] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 107 [99, 75, 43] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 107 [123, 75, 43] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(lo h 107 [105, 111, 99, 123, 75, 43] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(lo h 107 [108, 111, 99, 123, 75, 43] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(lo h 107 [108, 105, 99, 123, 75, 43] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(lo h 107 [108, 105, 111, 123, 75, 43] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(lo h 107 [108, 105, 111, 99, 75, 43] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(lo h 107 [108, 105, 111, 99, 123, 43] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(lo h 107 [108, 105, 111, 99, 123, 75] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(cy h [107, 108, 111, 112] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(cy h [107, 108, 123, 124] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(cy h [107, 111, 123, 127] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bi h 42 1 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bi h 42 1 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bi h 42 1 2 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bi h 42 1 3 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(bi h 42 1 4 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bi h 42 1 5 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 108 [107, 106, 112] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 108 [107, 106, 100] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 108 [107, 106, 124] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 108 [107, 106, 76] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 108 [107, 112, 100] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 108 [107, 112, 124] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 108 [107, 112, 76] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 108 [107, 112, 44] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 108 [107, 100, 124] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 108 [107, 100, 76] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 108 [107, 124, 76] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 108 [107, 124, 44] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 108 [106, 112, 100] (by decide)),by decide,by decide⟩

def code2720 : List Nat := [0x7d03881b40d6, 0x7103681ac09a, 0x7d03681ac0ca, 0x6d035819409a, 0x7d03681ac09a, 0x6d035813405a, 0x7d03881b40ca, 0x71036819409a, 0x7d03881b409a, 0x7d03881b405a, 0x7d036819409a, 0xec83e41c20da06a8324132059, 0xec83e41c20da06b8324132059, 0xec83e41b40d706a8324132059, 0xec83e41c20da06b8354132059, 0xec83841b40d706a8324132059, 0xec83e41c20da06b8354192059, 0x8103e81c40da, 0x43a1da, 0x4421da, 0x4461da, 0x4521da, 0x4561da, 0x4621da, 0x7003781b809c, 0x6f03701a809c, 0x6f037019809c, 0x7e03781b809c, 0x7003701a809c, 0x70037019809c, 0x7e03801b809c, 0x6e035019809c]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2720 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2720+i.val) = code2720[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2720 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2720+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2720 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 108 [106, 112, 124] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 108 [106, 112, 76] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 108 [106, 100, 124] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 108 [106, 100, 76] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 108 [106, 124, 76] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 108 [106, 76, 44] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 108 [112, 100, 124] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 108 [112, 100, 76] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 108 [112, 124, 76] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 108 [112, 124, 44] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 108 [100, 124, 76] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(lo h 108 [106, 112, 100, 124, 76, 44] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(lo h 108 [107, 112, 100, 124, 76, 44] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(lo h 108 [107, 106, 100, 124, 76, 44] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(lo h 108 [107, 106, 112, 124, 76, 44] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(lo h 108 [107, 106, 112, 100, 76, 44] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(lo h 108 [107, 106, 112, 100, 124, 44] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(cy h [108, 112, 124, 128] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bi h 43 1 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bi h 43 1 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bi h 43 1 2 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bi h 43 1 3 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bi h 43 1 4 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bi h 43 1 5 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 109 [110, 111, 77] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 109 [110, 105, 77] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 109 [110, 101, 77] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 109 [110, 125, 77] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 109 [111, 105, 77] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 109 [111, 101, 77] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 109 [111, 125, 77] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 109 [105, 101, 77] (by decide)),by decide,by decide⟩

def code2752 : List Nat := [0x7e03701a809c, 0x7e037019809c, 0xed83ec1be0dd06e034c19605b, 0x4361dc, 0x43e1dc, 0x44a1dc, 0x4521dc, 0x4561dc, 0x4621dc, 0x7103781b80d6, 0x7103781b80ce, 0x7f03881bc0dc, 0x6f03701ac0ce, 0x7f03781b80d6, 0x7f03781b80ce, 0x7103781ac0ce, 0x7f03881bc0d6, 0x7103781ac09e, 0x7f03881bc0ce, 0x71037819c09e, 0x71037819c05e, 0x7f03881bc09e, 0x7f03781ac0ce, 0x6f035819c09e, 0x7f03781ac09e, 0x7f037819c09e, 0xee83f41c20de06a833413a05d, 0xee83f41bc0db06a833413a05d, 0xee83f41c20de06d833413a05d, 0xee83f41c20de06d835413a05d, 0xee83841bc0db06a833413a05d, 0xee83f41c20de06d835419a05d]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2752 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2752+i.val) = code2752[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2752 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2752+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2752 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 109 [105, 125, 77] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 109 [101, 125, 77] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(lo h 109 [110, 111, 105, 101, 125, 45] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bi h 44 1 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bi h 44 1 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bi h 44 1 2 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bi h 44 1 3 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(bi h 44 1 4 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(bi h 44 1 5 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 110 [109, 112, 106] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 110 [109, 112, 102] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 110 [109, 112, 126] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 110 [109, 106, 102] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 110 [109, 106, 126] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 110 [109, 102, 126] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 110 [112, 106, 102] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 110 [112, 106, 126] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 110 [112, 106, 78] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 110 [112, 102, 126] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 110 [112, 102, 78] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 110 [112, 102, 46] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 110 [112, 126, 78] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 110 [106, 102, 126] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 110 [106, 102, 78] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 110 [106, 126, 78] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 110 [102, 126, 78] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(lo h 110 [112, 106, 102, 126, 78, 46] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(lo h 110 [109, 106, 102, 126, 78, 46] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(lo h 110 [109, 112, 102, 126, 78, 46] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(lo h 110 [109, 112, 106, 126, 78, 46] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(lo h 110 [109, 112, 106, 102, 78, 46] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(lo h 110 [109, 112, 106, 102, 126, 46] (by decide)),by decide,by decide⟩

def code2784 : List Nat := [0x8103f81c40de, 0x43a1de, 0x43e1de, 0x44a1de, 0x4521de, 0x4561de, 0x4621de, 0x7103801b80d8, 0x7103801b80d0, 0x8003881c00dc, 0x7103801b00d0, 0x8003881c00d8, 0x7103801b00a0, 0x7103801b0060, 0x8003881c00d0, 0x7103801a00a0, 0x8003881c00a0, 0x7003701b00d0, 0x8003801b80d8, 0x8003801b80d0, 0x8003801b00d0, 0x7003601a00a0, 0x8003801b00a0, 0x8003801a00a0, 0xef83fc1c00db06b833c13e05f, 0xef83fc1c20e006b833c13e05f, 0xef83fc1c20e006d833c13e05f, 0xef83fc1c20e006d835c13e05f, 0xef83841c00db06b833c13e05f, 0xef83fc1c20e006d835c19e05f, 0x8104001c40e0, 0x4361e0]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2784 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2784+i.val) = code2784[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2784 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2784+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2784 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(cy h [110, 112, 126, 128] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bi h 45 1 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bi h 45 1 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bi h 45 1 2 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bi h 45 1 3 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bi h 45 1 4 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bi h 45 1 5 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 111 [112, 109, 107] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 111 [112, 109, 103] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 111 [112, 109, 127] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 111 [112, 107, 103] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 111 [112, 107, 127] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 111 [112, 107, 79] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 111 [112, 107, 47] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 111 [112, 103, 127] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 111 [112, 103, 79] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 111 [112, 127, 79] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 111 [109, 107, 103] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 111 [109, 107, 127] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 111 [109, 103, 127] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 111 [107, 103, 127] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 111 [107, 103, 79] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 111 [107, 127, 79] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 111 [103, 127, 79] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(lo h 111 [109, 107, 103, 127, 79, 47] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(lo h 111 [112, 107, 103, 127, 79, 47] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(lo h 111 [112, 109, 103, 127, 79, 47] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(lo h 111 [112, 109, 107, 127, 79, 47] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(lo h 111 [112, 109, 107, 103, 79, 47] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(lo h 111 [112, 109, 107, 103, 127, 47] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(cy h [111, 112, 127, 128] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bi h 46 1 0 (by decide)),by decide,by decide⟩

def code2816 : List Nat := [0x4421e0, 0x44a1e0, 0x4521e0, 0x4561e0, 0x4621e0, 0x7103801bc0da, 0x7103801bc0d2, 0x8103881c00de, 0x7103801bc0a2, 0x7103801b40d2, 0x8103881c00da, 0x7103801b40a2, 0x8103881c00d2, 0x7103801a40a2, 0x8103881c00a2, 0x7103781b40d2, 0x8103881bc0da, 0x7103781b40a2, 0x8103881bc0d2, 0x7103781a40a2, 0x8103881bc0a2, 0x8103881b40d2, 0x7103681a40a2, 0x8103881b40a2, 0x8103881a40a2, 0xf084041c40dd06c8344142061, 0xf084041c40df06c8344142061, 0xf084041c40df06e8344142061, 0xf084041c40df06e8364142061, 0xf083881be0dd06c8344142061, 0xf084041c40df06e83641a2061, 0x43a1e2]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2816 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2816+i.val) = code2816[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2816 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2816+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2816 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bi h 46 1 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bi h 46 1 2 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bi h 46 1 3 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bi h 46 1 4 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bi h 46 1 5 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 112 [111, 110, 108] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 112 [111, 110, 104] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 112 [111, 110, 128] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 112 [111, 110, 80] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 112 [111, 108, 104] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 112 [111, 108, 128] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 112 [111, 108, 80] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 112 [111, 104, 128] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 112 [111, 104, 80] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 112 [111, 128, 80] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 112 [110, 108, 104] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 112 [110, 108, 128] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 112 [110, 108, 80] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 112 [110, 104, 128] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 112 [110, 104, 80] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 112 [110, 128, 80] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 112 [108, 104, 128] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 112 [108, 104, 80] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 112 [108, 128, 80] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 112 [104, 128, 80] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(lo h 112 [110, 108, 104, 128, 80, 48] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(lo h 112 [111, 108, 104, 128, 80, 48] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(lo h 112 [111, 110, 104, 128, 80, 48] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(lo h 112 [111, 110, 108, 128, 80, 48] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(lo h 112 [111, 110, 108, 104, 80, 48] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(lo h 112 [111, 110, 108, 104, 128, 48] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bi h 47 1 0 (by decide)),by decide,by decide⟩

def code2848 : List Nat := [0x4421e2, 0x44a1e2, 0x4521e2, 0x4561e2, 0x45c22c, 0x4621e2, 0x7403981c8064, 0x7603981c8064, 0x7a03981c8064, 0x730390188064, 0x730390148064, 0x7603a01c8064, 0x7a03a01c8064, 0x740390188064, 0x740390148064, 0x7a03b01c8064, 0x760390188064, 0x760390148064, 0x7a0390188064, 0x7a0390148064, 0xf183cc1d60e707283901860a3, 0x4361e4, 0x43e1e4, 0x4461e4, 0x44e1e4, 0x45a1e4, 0x4621e4, 0x7703a81cc0e4, 0x7b03a81cc0e4, 0x7503981c80c6, 0x7503981c80a6, 0x7b03b81cc0e4]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2848 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2848+i.val) = code2848[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2848 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2848+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2848 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bi h 47 1 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bi h 47 1 2 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bi h 47 1 3 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bi h 47 1 4 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(co h 10 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bi h 47 1 5 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 113 [114, 115, 49] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 113 [114, 117, 49] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 113 [114, 121, 49] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 113 [114, 97, 49] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 113 [114, 81, 49] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 113 [115, 117, 49] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 113 [115, 121, 49] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 113 [115, 97, 49] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 113 [115, 81, 49] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 113 [117, 121, 49] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 113 [117, 97, 49] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 113 [117, 81, 49] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 113 [121, 97, 49] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 113 [121, 81, 49] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(lo h 113 [114, 115, 117, 121, 97, 81] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bi h 48 1 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bi h 48 1 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bi h 48 1 2 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bi h 48 1 3 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bi h 48 1 4 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bi h 48 1 5 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 114 [113, 116, 118] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 114 [113, 116, 122] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 114 [113, 116, 98] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 114 [113, 116, 82] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 114 [113, 118, 122] (by decide)),by decide,by decide⟩

def code2880 : List Nat := [0x7703981c80c6, 0x7b03981c80c6, 0x7b03981c80a6, 0x73039018c0a6, 0xf283d41da0e9073031414a065, 0x43a1e6, 0x43e1e6, 0x4461e6, 0x44e1e6, 0x45a1e6, 0x4621e6, 0x7803a81d00e4, 0x7c03a81d00e4, 0x7503a01c80c8, 0x7503a01c80a8, 0x7c03c01d00e4, 0x7803a01c80c8, 0x7803a01c80a8, 0x7c03a01c80c8, 0x7c03a01c80a8, 0x7403901900a8, 0xf383dc1de0e9074031c14e067, 0x4361e8, 0x4421e8, 0x4461e8, 0x44e1e8, 0x45a1e8, 0x4621e8, 0x7d03c81d40e8, 0x7903a81d00ca, 0x7903a81d00aa, 0x7d03a81d00ca]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2880 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2880+i.val) = code2880[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2880 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2880+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2880 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 114 [113, 118, 98] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 114 [113, 122, 98] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 114 [113, 122, 82] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 114 [113, 98, 82] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(lo h 114 [116, 118, 122, 98, 82, 50] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bi h 49 1 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bi h 49 1 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(bi h 49 1 2 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(bi h 49 1 3 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(bi h 49 1 4 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bi h 49 1 5 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 115 [116, 113, 119] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 115 [116, 113, 123] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 115 [116, 113, 99] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 115 [116, 113, 83] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 115 [113, 119, 123] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 115 [113, 119, 99] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 115 [113, 119, 83] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 115 [113, 123, 99] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 115 [113, 123, 83] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 115 [113, 99, 83] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(lo h 115 [116, 119, 123, 99, 83, 51] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bi h 50 1 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bi h 50 1 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bi h 50 1 2 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bi h 50 1 3 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bi h 50 1 4 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bi h 50 1 5 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 116 [115, 120, 124] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 116 [115, 120, 100] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 116 [115, 120, 84] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 116 [115, 124, 100] (by decide)),by decide,by decide⟩

def code2912 : List Nat := [0x7d03a81d00aa, 0x7503a01940aa, 0x7d03c81d40e6, 0x7903a81cc0ca, 0x7903a81cc0aa, 0x7d03a81cc0ca, 0x7d03a81cc0aa, 0x7503981940aa, 0x7d03c81d40ca, 0x7d03c81d40aa, 0x7903a81940aa, 0x7d03a81940aa, 0xf483e41e20ea0728324152069, 0xf483e41e20ea0738324152069, 0xf483e41d40e70728324152069, 0xf483c41d40e70728324152069, 0xf483e41e20ea0738394152069, 0xf483e41e20ea0738394192069, 0x8103e81e40ea, 0x43a1ea, 0x4421ea, 0x4461ea, 0x44e1ea, 0x45a1ea, 0x4621ea, 0x7803b81d80e4, 0x7e03b81d80e4, 0x7703b01c80cc, 0x7e03c01d80e4, 0x7803b01c80cc, 0x7803b01c80ac, 0x7e03b01c80cc]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2912 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2912+i.val) = code2912[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2912 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2912+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2912 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 116 [115, 124, 84] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 116 [115, 100, 84] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 116 [114, 120, 124] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 116 [114, 120, 100] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 116 [114, 120, 84] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 116 [114, 124, 100] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 116 [114, 124, 84] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 116 [114, 100, 84] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 116 [120, 124, 100] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 116 [120, 124, 84] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 116 [120, 100, 84] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 116 [124, 100, 84] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(lo h 116 [114, 120, 124, 100, 84, 52] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(lo h 116 [115, 120, 124, 100, 84, 52] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(lo h 116 [115, 114, 124, 100, 84, 52] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(lo h 116 [115, 114, 120, 100, 84, 52] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(lo h 116 [115, 114, 120, 124, 84, 52] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(lo h 116 [115, 114, 120, 124, 100, 52] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(cy h [116, 120, 124, 128] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bi h 51 1 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bi h 51 1 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bi h 51 1 2 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bi h 51 1 3 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bi h 51 1 4 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bi h 51 1 5 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 117 [118, 119, 113] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 117 [118, 113, 125] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 117 [118, 113, 101] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 117 [119, 113, 125] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 117 [119, 113, 101] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 117 [119, 113, 85] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 117 [113, 125, 101] (by decide)),by decide,by decide⟩

def code2944 : List Nat := [0x7e03b01c80ac, 0x7603901980ac, 0xf583ec1de0ed076032c15606b, 0x4361ec, 0x43e1ec, 0x44a1ec, 0x44e1ec, 0x45a1ec, 0x4621ec, 0x7903b81d80ae, 0x7f03b81d80ae, 0x7703b019c0ae, 0x7903b81cc0ae, 0x7f03c81dc0ae, 0x7903b819c0ae, 0x7f03b81cc0ae, 0x77039819c0ae, 0x7f03b819c0ae, 0xf683f41e20ee075839419a06d, 0x43a1ee, 0x43e1ee, 0x44a1ee, 0x45a1ee, 0x4621ee, 0x8003c81e00ec, 0x7903c01d80d0, 0x7903c01d80b0, 0x8003c81e00e8, 0x7903c01d00d0, 0x7903c01d00b0, 0x8003c81e00d0, 0x8003c81e00b0]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2944 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2944+i.val) = code2944[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2944 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2944+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2944 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 117 [113, 125, 85] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 117 [113, 101, 85] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(lo h 117 [118, 119, 125, 101, 85, 53] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bi h 52 1 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bi h 52 1 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bi h 52 1 2 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bi h 52 1 3 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(bi h 52 1 4 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(bi h 52 1 5 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 118 [117, 120, 86] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 118 [117, 126, 86] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 118 [117, 102, 86] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 118 [120, 114, 86] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 118 [120, 126, 86] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 118 [120, 102, 86] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 118 [114, 126, 86] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 118 [114, 102, 86] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 118 [126, 102, 86] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(lo h 118 [117, 120, 114, 126, 102, 54] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bi h 53 1 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bi h 53 1 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bi h 53 1 2 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bi h 53 1 4 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bi h 53 1 5 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 119 [120, 117, 127] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 119 [120, 117, 103] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 119 [120, 117, 87] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 119 [120, 115, 127] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 119 [120, 115, 103] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 119 [120, 115, 87] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 119 [120, 127, 103] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 119 [120, 127, 87] (by decide)),by decide,by decide⟩

def code2976 : List Nat := [0x7903c01a00b0, 0x8003c01d80d0, 0x8003c01d80b0, 0x7803b01a00b0, 0x8003c01d00d0, 0x8003c01d00b0, 0x7803a01a00b0, 0x8003c01a00b0, 0xf783fc1e00eb073833c15e06f, 0xf783fc1e20f0073833c15e06f, 0xf783fc1e20f0075833c15e06f, 0xf783c41e00eb073833c15e06f, 0xf783fc1e20f0075839c15e06f, 0xf783fc1e20f0075839c19e06f, 0x8104001e40f0, 0x4361f0, 0x4421f0, 0x44a1f0, 0x44e1f0, 0x45a1f0, 0x4621f0, 0x7903c01dc0ea, 0x8103c81e00ee, 0x7903c01dc0d2, 0x8103c81e00ea, 0x7903c01d40d2, 0x7903c01d40b2, 0x8103c81e00d2, 0x8103c81e00b2, 0x7903c01a40b2, 0x8103c81dc0ea, 0x7903b81d40d2]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2976 : ∀ i : Fin 32, (Classical.choose p1221Roots) (2976+i.val) = code2976[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2976 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (2976+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2976 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 119 [120, 103, 87] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 119 [117, 127, 103] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 119 [117, 127, 87] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 119 [117, 103, 87] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 119 [115, 127, 103] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 119 [115, 127, 87] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 119 [115, 103, 87] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 119 [127, 103, 87] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(lo h 119 [117, 115, 127, 103, 87, 55] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(lo h 119 [120, 115, 127, 103, 87, 55] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(lo h 119 [120, 117, 127, 103, 87, 55] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(lo h 119 [120, 117, 115, 103, 87, 55] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(lo h 119 [120, 117, 115, 127, 87, 55] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(lo h 119 [120, 117, 115, 127, 103, 55] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(cy h [119, 120, 127, 128] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bi h 54 1 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bi h 54 1 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(bi h 54 1 2 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bi h 54 1 3 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bi h 54 1 4 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bi h 54 1 5 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 120 [119, 118, 116] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 120 [119, 118, 128] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 120 [119, 118, 104] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 120 [119, 116, 128] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 120 [119, 116, 104] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 120 [119, 116, 88] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(u h 120 [119, 128, 104] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(u h 120 [119, 128, 88] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(u h 120 [119, 104, 88] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 120 [118, 116, 128] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 120 [118, 116, 104] (by decide)),by decide,by decide⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem range {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (j : Nat) (hl : 1504 ≤ j) (hh : j<3008) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) j)
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  by_cases e0_23 : j < 2240
  · by_cases e0_11 : j < 1856
    · by_cases e0_5 : j < 1664
      · by_cases e0_2 : j < 1568
        · by_cases e0_1 : j < 1536
          · have v := valid1504 h sub fit ⟨j-1504,by omega⟩
            rw [show 1504+(j-1504)=j by omega] at v
            exact v
          · have v := valid1536 h sub fit ⟨j-1536,by omega⟩
            rw [show 1536+(j-1536)=j by omega] at v
            exact v
        · by_cases e2_3 : j < 1600
          · have v := valid1568 h sub fit ⟨j-1568,by omega⟩
            rw [show 1568+(j-1568)=j by omega] at v
            exact v
          · by_cases e3_4 : j < 1632
            · have v := valid1600 h sub fit ⟨j-1600,by omega⟩
              rw [show 1600+(j-1600)=j by omega] at v
              exact v
            · have v := valid1632 h sub fit ⟨j-1632,by omega⟩
              rw [show 1632+(j-1632)=j by omega] at v
              exact v
      · by_cases e5_8 : j < 1760
        · by_cases e5_6 : j < 1696
          · have v := valid1664 h sub fit ⟨j-1664,by omega⟩
            rw [show 1664+(j-1664)=j by omega] at v
            exact v
          · by_cases e6_7 : j < 1728
            · have v := valid1696 h sub fit ⟨j-1696,by omega⟩
              rw [show 1696+(j-1696)=j by omega] at v
              exact v
            · have v := valid1728 h sub fit ⟨j-1728,by omega⟩
              rw [show 1728+(j-1728)=j by omega] at v
              exact v
        · by_cases e8_9 : j < 1792
          · have v := valid1760 h sub fit ⟨j-1760,by omega⟩
            rw [show 1760+(j-1760)=j by omega] at v
            exact v
          · by_cases e9_10 : j < 1824
            · have v := valid1792 h sub fit ⟨j-1792,by omega⟩
              rw [show 1792+(j-1792)=j by omega] at v
              exact v
            · have v := valid1824 h sub fit ⟨j-1824,by omega⟩
              rw [show 1824+(j-1824)=j by omega] at v
              exact v
    · by_cases e11_17 : j < 2048
      · by_cases e11_14 : j < 1952
        · by_cases e11_12 : j < 1888
          · have v := valid1856 h sub fit ⟨j-1856,by omega⟩
            rw [show 1856+(j-1856)=j by omega] at v
            exact v
          · by_cases e12_13 : j < 1920
            · have v := valid1888 h sub fit ⟨j-1888,by omega⟩
              rw [show 1888+(j-1888)=j by omega] at v
              exact v
            · have v := valid1920 h sub fit ⟨j-1920,by omega⟩
              rw [show 1920+(j-1920)=j by omega] at v
              exact v
        · by_cases e14_15 : j < 1984
          · have v := valid1952 h sub fit ⟨j-1952,by omega⟩
            rw [show 1952+(j-1952)=j by omega] at v
            exact v
          · by_cases e15_16 : j < 2016
            · have v := valid1984 h sub fit ⟨j-1984,by omega⟩
              rw [show 1984+(j-1984)=j by omega] at v
              exact v
            · have v := valid2016 h sub fit ⟨j-2016,by omega⟩
              rw [show 2016+(j-2016)=j by omega] at v
              exact v
      · by_cases e17_20 : j < 2144
        · by_cases e17_18 : j < 2080
          · have v := valid2048 h sub fit ⟨j-2048,by omega⟩
            rw [show 2048+(j-2048)=j by omega] at v
            exact v
          · by_cases e18_19 : j < 2112
            · have v := valid2080 h sub fit ⟨j-2080,by omega⟩
              rw [show 2080+(j-2080)=j by omega] at v
              exact v
            · have v := valid2112 h sub fit ⟨j-2112,by omega⟩
              rw [show 2112+(j-2112)=j by omega] at v
              exact v
        · by_cases e20_21 : j < 2176
          · have v := valid2144 h sub fit ⟨j-2144,by omega⟩
            rw [show 2144+(j-2144)=j by omega] at v
            exact v
          · by_cases e21_22 : j < 2208
            · have v := valid2176 h sub fit ⟨j-2176,by omega⟩
              rw [show 2176+(j-2176)=j by omega] at v
              exact v
            · have v := valid2208 h sub fit ⟨j-2208,by omega⟩
              rw [show 2208+(j-2208)=j by omega] at v
              exact v
  · by_cases e23_35 : j < 2624
    · by_cases e23_29 : j < 2432
      · by_cases e23_26 : j < 2336
        · by_cases e23_24 : j < 2272
          · have v := valid2240 h sub fit ⟨j-2240,by omega⟩
            rw [show 2240+(j-2240)=j by omega] at v
            exact v
          · by_cases e24_25 : j < 2304
            · have v := valid2272 h sub fit ⟨j-2272,by omega⟩
              rw [show 2272+(j-2272)=j by omega] at v
              exact v
            · have v := valid2304 h sub fit ⟨j-2304,by omega⟩
              rw [show 2304+(j-2304)=j by omega] at v
              exact v
        · by_cases e26_27 : j < 2368
          · have v := valid2336 h sub fit ⟨j-2336,by omega⟩
            rw [show 2336+(j-2336)=j by omega] at v
            exact v
          · by_cases e27_28 : j < 2400
            · have v := valid2368 h sub fit ⟨j-2368,by omega⟩
              rw [show 2368+(j-2368)=j by omega] at v
              exact v
            · have v := valid2400 h sub fit ⟨j-2400,by omega⟩
              rw [show 2400+(j-2400)=j by omega] at v
              exact v
      · by_cases e29_32 : j < 2528
        · by_cases e29_30 : j < 2464
          · have v := valid2432 h sub fit ⟨j-2432,by omega⟩
            rw [show 2432+(j-2432)=j by omega] at v
            exact v
          · by_cases e30_31 : j < 2496
            · have v := valid2464 h sub fit ⟨j-2464,by omega⟩
              rw [show 2464+(j-2464)=j by omega] at v
              exact v
            · have v := valid2496 h sub fit ⟨j-2496,by omega⟩
              rw [show 2496+(j-2496)=j by omega] at v
              exact v
        · by_cases e32_33 : j < 2560
          · have v := valid2528 h sub fit ⟨j-2528,by omega⟩
            rw [show 2528+(j-2528)=j by omega] at v
            exact v
          · by_cases e33_34 : j < 2592
            · have v := valid2560 h sub fit ⟨j-2560,by omega⟩
              rw [show 2560+(j-2560)=j by omega] at v
              exact v
            · have v := valid2592 h sub fit ⟨j-2592,by omega⟩
              rw [show 2592+(j-2592)=j by omega] at v
              exact v
    · by_cases e35_41 : j < 2816
      · by_cases e35_38 : j < 2720
        · by_cases e35_36 : j < 2656
          · have v := valid2624 h sub fit ⟨j-2624,by omega⟩
            rw [show 2624+(j-2624)=j by omega] at v
            exact v
          · by_cases e36_37 : j < 2688
            · have v := valid2656 h sub fit ⟨j-2656,by omega⟩
              rw [show 2656+(j-2656)=j by omega] at v
              exact v
            · have v := valid2688 h sub fit ⟨j-2688,by omega⟩
              rw [show 2688+(j-2688)=j by omega] at v
              exact v
        · by_cases e38_39 : j < 2752
          · have v := valid2720 h sub fit ⟨j-2720,by omega⟩
            rw [show 2720+(j-2720)=j by omega] at v
            exact v
          · by_cases e39_40 : j < 2784
            · have v := valid2752 h sub fit ⟨j-2752,by omega⟩
              rw [show 2752+(j-2752)=j by omega] at v
              exact v
            · have v := valid2784 h sub fit ⟨j-2784,by omega⟩
              rw [show 2784+(j-2784)=j by omega] at v
              exact v
      · by_cases e41_44 : j < 2912
        · by_cases e41_42 : j < 2848
          · have v := valid2816 h sub fit ⟨j-2816,by omega⟩
            rw [show 2816+(j-2816)=j by omega] at v
            exact v
          · by_cases e42_43 : j < 2880
            · have v := valid2848 h sub fit ⟨j-2848,by omega⟩
              rw [show 2848+(j-2848)=j by omega] at v
              exact v
            · have v := valid2880 h sub fit ⟨j-2880,by omega⟩
              rw [show 2880+(j-2880)=j by omega] at v
              exact v
        · by_cases e44_45 : j < 2944
          · have v := valid2912 h sub fit ⟨j-2912,by omega⟩
            rw [show 2912+(j-2912)=j by omega] at v
            exact v
          · by_cases e45_46 : j < 2976
            · have v := valid2944 h sub fit ⟨j-2944,by omega⟩
              rw [show 2944+(j-2944)=j by omega] at v
              exact v
            · have v := valid2976 h sub fit ⟨j-2976,by omega⟩
              rw [show 2976+(j-2976)=j by omega] at v
              exact v

end P1221CollectivePhysical

open Wedge Q7.FiveReach CertFive
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R2_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R2_H2_R1.H2
  dsimp only
  intro s q inj adj y hy t u z hg f hf j hl hh
  let p : Wedge.Path := fun i => (s i,q i)
  have good : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq),adj⟩
  obtain ⟨nt,nu,st,pu,sz,ar,bal,ne,full,zc⟩ := hg
  have sh : Wedge.Sheet p 5 t u := ⟨good,nt,nu,st,pu,sz,ar,bal⟩
  have h : Physical u t p := ⟨good,sh,ne,fun x hx => (sh.ports x).mp ((full x).mpr (by
    simp only [CertFive.ports,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    tauto))⟩
  have zcoord (i : Fin 52) : (z i).val = col p i + 64*layer p i := zc i
  have idz (i : Fin 52) : idAt p i=(z i).val+1 := by
    rw [zcoord]
    unfold idAt CertFive.slot
    omega
  have pc (i : Fin 52) : col p i=(z i).val%64 := by
    rw [zcoord]
    have lt := col_lt p i
    omega
  have sub : [0,12,48,21] ⊆ u := by
    intro x hx
    apply (full x).mpr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    tauto
  have fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] u := by
    refine ⟨y, ?_, (full y).mpr (by simp), ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy ⊢; tauto
    · intro x hx; exact (full x).mp hx
  have agree : ∀ n, 0<n → f n = Q7.FiveReach.total t p u n := p1221TotalEq y z h full idz pc f hf
  obtain ⟨hm,h0,h1⟩ := P1221CollectivePhysical.range h sub fit j hl hh
  obtain ⟨k,hk,hv⟩ := hm
  have hk2 : 0 < k/2 := by
    by_contra he
    have t : k=0 ∨ k=1 := by omega
    rcases t with rfl | rfl
    · exact Bool.noConfusion (hk.symm.trans h0)
    · exact Bool.noConfusion (hk.symm.trans h1)
  exact ⟨k,hk,(agree (k/2) hk2).trans hv⟩

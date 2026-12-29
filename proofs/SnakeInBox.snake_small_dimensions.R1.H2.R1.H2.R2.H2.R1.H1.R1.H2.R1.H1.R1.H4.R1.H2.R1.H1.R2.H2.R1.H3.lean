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

def code3008 : List Nat := [0x8103c81dc0d2, 0x8103c81d40d2, 0x8103c81d40b2, 0x7903a81a40b2, 0xf884041e40ed0748344162071, 0xf884041e40ef0748344162071, 0xf884041e40ef0768344162071, 0xf883c81de0ed0748344162071, 0xf884041e40ef07683a4162071, 0xf884041e40ef07683a41a2071, 0x43a1f2, 0x4421f2, 0x44a1f2, 0x44e1f2, 0x454228, 0x45a1f2, 0x4621f2, 0x7c03d81e80e4, 0x7e03d81e80e4, 0x7b03d01c80d4, 0x7b03d01c80b4, 0x7e03e01e80e4, 0x7c03d01c80d4, 0x7c03d01c80b4, 0x7e03d01c80d4, 0x7e03d01c80b4, 0x7a03901a80b4, 0xf983ec1ee0f507a034c166073, 0x4361f4, 0x43e1f4, 0x4461f4, 0x4521f4]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3008 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3008+i.val) = code3008[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3008 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3008+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3008 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 120 [118, 128, 104] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 120 [116, 128, 104] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 120 [116, 128, 88] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 120 [116, 104, 88] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(lo h 120 [118, 116, 128, 104, 88, 56] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(lo h 120 [119, 116, 128, 104, 88, 56] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(lo h 120 [119, 118, 128, 104, 88, 56] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(lo h 120 [119, 118, 116, 104, 88, 56] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(lo h 120 [119, 118, 116, 128, 88, 56] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(lo h 120 [119, 118, 116, 128, 104, 56] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bi h 55 1 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bi h 55 1 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bi h 55 1 2 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bi h 55 1 3 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(co h 9 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bi h 55 1 4 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bi h 55 1 5 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 121 [122, 123, 113] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 121 [122, 125, 113] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 121 [122, 113, 105] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 121 [122, 113, 89] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 121 [123, 125, 113] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 121 [123, 113, 105] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 121 [123, 113, 89] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 121 [125, 113, 105] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(u h 121 [125, 113, 89] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(u h 121 [113, 105, 89] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(lo h 121 [122, 123, 125, 105, 89, 57] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bi h 56 1 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 56 1 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bi h 56 1 2 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bi h 56 1 3 (by decide)),by decide,by decide⟩

def code3040 : List Nat := [0x45a1f4, 0x4621f4, 0x7f03e81ec0f4, 0x7d03d81e80d6, 0x7d03d81e80b6, 0x7f03d81e80d6, 0x7f03d81e80b6, 0x7b03d01ac0b6, 0x7f03e81ec0e6, 0x7f03e81ec0d6, 0x7f03e81ec0b6, 0x7f03e81ec076, 0x7d03d81cc0d6, 0x7d03d81cc0b6, 0x7d03d81ac0b6, 0x7d03d816c076, 0x7f03d81cc0d6, 0x7f03d81cc0b6, 0x7f03d81ac0b6, 0x7b03981ac0b6, 0xfa83f41f20f6072835416a075, 0xfa83f41ec0f3072835416a075, 0xfa83e41ec0f3072835416a075, 0xfa83f41f20f6079835416a075, 0xfa83f41f20f6079839416a075, 0xfa83f41f20f607983941aa075, 0x8103f81f40f6, 0x43a1f6, 0x43e1f6, 0x4461f6, 0x4521f6, 0x45a1f6]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3040 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3040+i.val) = code3040[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3040 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3040+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3040 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bi h 56 1 4 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bi h 56 1 5 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 122 [121, 124, 126] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 122 [121, 124, 106] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 122 [121, 124, 90] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 122 [121, 126, 106] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 122 [121, 126, 90] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 122 [121, 106, 90] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 122 [124, 126, 114] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 122 [124, 126, 106] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 122 [124, 126, 90] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 122 [124, 126, 58] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 122 [124, 114, 106] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 122 [124, 114, 90] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 122 [124, 106, 90] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 122 [124, 90, 58] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 122 [126, 114, 106] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 122 [126, 114, 90] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 122 [126, 106, 90] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 122 [114, 106, 90] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(lo h 122 [124, 126, 114, 106, 90, 58] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(lo h 122 [121, 126, 114, 106, 90, 58] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(lo h 122 [121, 124, 114, 106, 90, 58] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(lo h 122 [121, 124, 126, 106, 90, 58] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(lo h 122 [121, 124, 126, 114, 90, 58] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(lo h 122 [121, 124, 126, 114, 106, 58] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(cy h [122, 124, 126, 128] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bi h 57 1 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bi h 57 1 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 57 1 2 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bi h 57 1 3 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bi h 57 1 4 (by decide)),by decide,by decide⟩

def code3072 : List Nat := [0x4621f6, 0x8003e81f00f4, 0x7d03e01e80d8, 0x7d03e01e80b8, 0x8003e81f00e8, 0x8003e81f00d8, 0x8003e81f00b8, 0x7d03e01d00d8, 0x7d03e01d00b8, 0x7d03e01b00b8, 0x8003e01e80d8, 0x8003e01e80b8, 0x7c03d01b00b8, 0x8003e01d00d8, 0x8003e01d00b8, 0x8003e01b00b8, 0x7c03a01b00b8, 0xfb83fc1f00f3073835c16e077, 0xfb83fc1f20f8073835c16e077, 0xfb83e41f00f3073835c16e077, 0xfb83fc1f20f8079835c16e077, 0xfb83fc1f20f8079839c16e077, 0xfb83fc1f20f8079839c1ae077, 0x8104001f40f8, 0x4361f8, 0x4421f8, 0x4461f8, 0x4521f8, 0x45a1f8, 0x4621f8, 0x8103e81f00f6, 0x7d03e01ec0ea]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3072 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3072+i.val) = code3072[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3072 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3072+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3072 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bi h 57 1 5 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 123 [124, 121, 127] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 123 [124, 121, 107] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 123 [124, 121, 91] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 123 [124, 127, 115] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 123 [124, 127, 107] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 123 [124, 127, 91] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 123 [124, 115, 107] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 123 [124, 115, 91] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 123 [124, 107, 91] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 123 [121, 127, 107] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 123 [121, 127, 91] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 123 [121, 107, 91] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 123 [127, 115, 107] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 123 [127, 115, 91] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 123 [127, 107, 91] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 123 [115, 107, 91] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(lo h 123 [121, 127, 115, 107, 91, 59] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(lo h 123 [124, 127, 115, 107, 91, 59] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(lo h 123 [124, 121, 115, 107, 91, 59] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(lo h 123 [124, 121, 127, 107, 91, 59] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(lo h 123 [124, 121, 127, 115, 91, 59] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(lo h 123 [124, 121, 127, 115, 107, 59] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(cy h [123, 124, 127, 128] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bi h 58 1 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bi h 58 1 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bi h 58 1 2 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bi h 58 1 3 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bi h 58 1 4 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 58 1 5 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(u h 124 [123, 122, 128] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 124 [123, 122, 116] (by decide)),by decide,by decide⟩

def code3104 : List Nat := [0x7d03e01ec0da, 0x7d03e01ec0ba, 0x8103e81f00ea, 0x8103e81f00da, 0x8103e81f00ba, 0x7d03e01d40da, 0x7d03e01d40ba, 0x7d03e01b40ba, 0x8103e81ec0ea, 0x8103e81ec0da, 0x8103e81ec0ba, 0x7d03d81d40da, 0x7d03d81d40ba, 0x7d03d81b40ba, 0x8103e81d40da, 0x8103e81d40ba, 0x8103e81b40ba, 0x7d03a81b40ba, 0xfc84041f40f50748364172079, 0xfc84041f40f70748364172079, 0xfc83e81ee0f50748364172079, 0xfc84041f40f707a8364172079, 0xfc84041f40f707a83a4172079, 0xfc84041f40f707a83a41b2079, 0x43a1fa, 0x4421fa, 0x4461fa, 0x44c224, 0x4521fa, 0x45a1fa, 0x4621fa, 0x8003f81f80f4]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3104 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3104+i.val) = code3104[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3104 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3104+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3104 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 124 [123, 122, 108] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 124 [123, 122, 92] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 124 [123, 128, 116] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 124 [123, 128, 108] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 124 [123, 128, 92] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 124 [123, 116, 108] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 124 [123, 116, 92] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 124 [123, 108, 92] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 124 [122, 128, 116] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 124 [122, 128, 108] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 124 [122, 128, 92] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 124 [122, 116, 108] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 124 [122, 116, 92] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 124 [122, 108, 92] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 124 [128, 116, 108] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 124 [128, 116, 92] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 124 [128, 108, 92] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 124 [116, 108, 92] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(lo h 124 [122, 128, 116, 108, 92, 60] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(lo h 124 [123, 128, 116, 108, 92, 60] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(lo h 124 [123, 122, 116, 108, 92, 60] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(lo h 124 [123, 122, 128, 108, 92, 60] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(lo h 124 [123, 122, 128, 116, 92, 60] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(lo h 124 [123, 122, 128, 116, 108, 60] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bi h 59 1 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bi h 59 1 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bi h 59 1 2 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(co h 8 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bi h 59 1 3 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 59 1 4 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bi h 59 1 5 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(u h 125 [126, 127, 121] (by decide)),by decide,by decide⟩

def code3136 : List Nat := [0x8003f81f80ec, 0x8003f81f80dc, 0x8003f81f80bc, 0x8003f81f807c, 0x7f03f01e80dc, 0x7f03f01e80bc, 0x7f03f01e807c, 0x7f03f01d80dc, 0x7f03f01d80bc, 0x7f03f01d807c, 0x7f03f01b807c, 0x7f03f017807c, 0x8003f01e80dc, 0x8003f01e80bc, 0x8003f01e807c, 0x8003f01d80dc, 0x8003f01d80bc, 0x8003f01d807c, 0x8003f01b807c, 0x8003f017807c, 0x7e03d01b807c, 0x7e03d017807c, 0x7e03b01b807c, 0x7e03b017807c, 0xfd83fc1f80f3075836c17607b, 0xfd83f41f80f3075836c17607b, 0xfd83fc1fa0fc075836c17607b, 0xfd83fc1fa0fc079836c17607b, 0xfd83fc1fa0fc07983ac17607b, 0xfd83fc1fa0fc07983ac1b607b, 0xfd83fc1fa0fc07983ac1b60bb, 0x8104001fc0fc]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3136 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3136+i.val) = code3136[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3136 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3136+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3136 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(u h 125 [126, 127, 117] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(u h 125 [126, 127, 109] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(u h 125 [126, 127, 93] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 125 [126, 127, 61] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 125 [126, 121, 109] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 125 [126, 121, 93] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 125 [126, 121, 61] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 125 [126, 117, 109] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 125 [126, 117, 93] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 125 [126, 117, 61] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 125 [126, 109, 61] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 125 [126, 93, 61] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 125 [127, 121, 109] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 125 [127, 121, 93] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 125 [127, 121, 61] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 125 [127, 117, 109] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 125 [127, 117, 93] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 125 [127, 117, 61] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 125 [127, 109, 61] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 125 [127, 93, 61] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 125 [121, 109, 61] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 125 [121, 93, 61] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 125 [117, 109, 61] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 125 [117, 93, 61] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(lo h 125 [127, 121, 117, 109, 93, 61] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(lo h 125 [126, 121, 117, 109, 93, 61] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(lo h 125 [126, 127, 117, 109, 93, 61] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(lo h 125 [126, 127, 121, 109, 93, 61] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(lo h 125 [126, 127, 121, 117, 93, 61] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(lo h 125 [126, 127, 121, 117, 109, 61] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(lo h 125 [126, 127, 121, 117, 109, 93] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(cy h [125, 126, 127, 128] (by decide)),by decide,by decide⟩

def code3168 : List Nat := [0x4361fc, 0x43e1fc, 0x44a1fc, 0x4521fc, 0x45a1fc, 0x4621fc, 0x8103f81f80f6, 0x8103f81f80ee, 0x8103f81f80de, 0x8103f81f80be, 0x7f03f01ec0ee, 0x7f03f01ec0de, 0x7f03f01ec0be, 0x7f03f01dc0de, 0x7f03f01bc0be, 0x8103f81ec0ee, 0x8103f81ec0de, 0x8103f81ec0be, 0x8103f81dc0de, 0x8103f81bc0be, 0x7f03d81dc0de, 0x7f03d81bc0be, 0xfe84041fc0f5076837417a07d, 0xfe83f81f60f5076837417a07d, 0xfe84041fc0fb076837417a07d, 0xfe84041fc0fb07a837417a07d, 0xfe84041fc0fb07a83b417a07d, 0xfe84041fc0fb07a83b41ba07d, 0x43a1fe, 0x43e1fe, 0x444220, 0x44a1fe]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3168 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3168+i.val) = code3168[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3168 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3168+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3168 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bi h 60 1 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bi h 60 1 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bi h 60 1 2 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bi h 60 1 3 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bi h 60 1 4 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bi h 60 1 5 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 126 [125, 128, 122] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 126 [125, 128, 118] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 126 [125, 128, 110] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 126 [125, 128, 94] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 126 [125, 122, 118] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 126 [125, 122, 110] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 126 [125, 122, 94] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 126 [125, 118, 110] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 126 [125, 110, 94] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 126 [128, 122, 118] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 126 [128, 122, 110] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 126 [128, 122, 94] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 126 [128, 118, 110] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 126 [128, 110, 94] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 126 [122, 118, 110] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 126 [122, 110, 94] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(lo h 126 [128, 122, 118, 110, 94, 62] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(lo h 126 [125, 122, 118, 110, 94, 62] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(lo h 126 [125, 128, 118, 110, 94, 62] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(lo h 126 [125, 128, 122, 110, 94, 62] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(lo h 126 [125, 128, 122, 118, 94, 62] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(lo h 126 [125, 128, 122, 118, 110, 62] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bi h 61 1 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 61 1 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(co h 7 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bi h 61 1 2 (by decide)),by decide,by decide⟩

def code3200 : List Nat := [0x4521fe, 0x45a1fe, 0x4621fe, 0x8104001f80f8, 0x8104001f80f0, 0x8104001f80e0, 0x8104001f80c0, 0x8104001f00f0, 0x8104001f00e0, 0x8104001f00c0, 0x8104001e00e0, 0x8104001e00c0, 0x8104001c00c0, 0x8003f01f00f0, 0x8003f01f00e0, 0x8003f01f00c0, 0x8003f01e00e0, 0x8003f01e00c0, 0x8003f01c00c0, 0x8003e01e00e0, 0x8003e01e00c0, 0x8003e01c00c0, 0x8003c01c00c0, 0xff84001f60f7077837c17e07f, 0xff84042000f7077837c17e07f, 0xff84042000fb077837c17e07f, 0xff84042000fb07b837c17e07f, 0xff84042000fb07b83bc17e07f, 0xff84042000fb07b83bc1be07f, 0x436200, 0x43c21c, 0x442200]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3200 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3200+i.val) = code3200[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3200 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3200+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3200 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bi h 61 1 3 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bi h 61 1 4 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bi h 61 1 5 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(u h 127 [128, 125, 123] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 127 [128, 125, 119] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 127 [128, 125, 111] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 127 [128, 125, 95] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 127 [128, 123, 119] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 127 [128, 123, 111] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 127 [128, 123, 95] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 127 [128, 119, 111] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 127 [128, 119, 95] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 127 [128, 111, 95] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 127 [125, 123, 119] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 127 [125, 123, 111] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 127 [125, 123, 95] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 127 [125, 119, 111] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 127 [125, 119, 95] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 127 [125, 111, 95] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 127 [123, 119, 111] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 127 [123, 119, 95] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 127 [123, 111, 95] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 127 [119, 111, 95] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(lo h 127 [125, 123, 119, 111, 95, 63] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(lo h 127 [128, 123, 119, 111, 95, 63] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(lo h 127 [128, 125, 119, 111, 95, 63] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(lo h 127 [128, 125, 123, 111, 95, 63] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(lo h 127 [128, 125, 123, 119, 95, 63] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(lo h 127 [128, 125, 123, 119, 111, 63] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bi h 62 1 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(co h 6 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bi h 62 1 1 (by decide)),by decide,by decide⟩

def code3232 : List Nat := [0x44a200, 0x452200, 0x45a200, 0x462200, 0x8104001fc0fa, 0x8104001fc0f2, 0x8104001fc0e2, 0x8104001fc0c2, 0x8104001fc082, 0x8104001f40f2, 0x8104001f40e2, 0x8104001f40c2, 0x8104001e40e2, 0x8104001e40c2, 0x8104001c40c2, 0x8103f81f40f2, 0x8103f81f40e2, 0x8103f81f40c2, 0x8103f81e40e2, 0x8103f81e40c2, 0x8103f81c40c2, 0x8103e81e40e2, 0x8103e81e40c2, 0x8103e81c40c2, 0x8103c81c40c2, 0x10084081fa0f90788384182081, 0x10084081fe0f90788384182081, 0x10084081fe0fd0788384182081, 0x10084081fe0fd07c8384182081, 0x10084081fe0fd07c83c4182081, 0x10084081fe0fd07c83c41c2081, 0x43a202]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3232 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3232+i.val) = code3232[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3232 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3232+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3232 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bi h 62 1 2 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bi h 62 1 3 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bi h 62 1 4 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bi h 62 1 5 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(u h 128 [127, 126, 124] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(u h 128 [127, 126, 120] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(u h 128 [127, 126, 112] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(u h 128 [127, 126, 96] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(u h 128 [127, 126, 64] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(u h 128 [127, 124, 120] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(u h 128 [127, 124, 112] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(u h 128 [127, 124, 96] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(u h 128 [127, 120, 112] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(u h 128 [127, 120, 96] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(u h 128 [127, 112, 96] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(u h 128 [126, 124, 120] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(u h 128 [126, 124, 112] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(u h 128 [126, 124, 96] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(u h 128 [126, 120, 112] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(u h 128 [126, 120, 96] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(u h 128 [126, 112, 96] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(u h 128 [124, 120, 112] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(u h 128 [124, 120, 96] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(u h 128 [124, 112, 96] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(u h 128 [120, 112, 96] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(lo h 128 [126, 124, 120, 112, 96, 64] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(lo h 128 [127, 124, 120, 112, 96, 64] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(lo h 128 [127, 126, 120, 112, 96, 64] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(lo h 128 [127, 126, 124, 112, 96, 64] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(lo h 128 [127, 126, 124, 120, 96, 64] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(lo h 128 [127, 126, 124, 120, 112, 64] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bi h 63 1 0 (by decide)),by decide,by decide⟩

def code3264 : List Nat := [0x442202, 0x44a202, 0x452202, 0x45a202, 0x462202, 0x2ab1438a144ce265131897c492241, 0x484011, 0x484091, 0x494019, 0x494099, 0x4c002f, 0x4c00af, 0x4c8033, 0x4c80b3, 0x4cc035, 0x4cc0b5, 0x4d0037, 0x4d00b7, 0x50c055, 0x50c0d5, 0x510057, 0x5100d7, 0x55807b, 0x5580fb, 0x10c006, 0x110008, 0x11400a, 0x11800c, 0x11c00e, 0x120010, 0x128014, 0x12c016]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3264 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3264+i.val) = code3264[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3264 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3264+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3264 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bi h 63 1 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bi h 63 1 2 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bi h 63 1 3 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bi h 63 1 4 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bi h 63 1 5 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Fifth.pick fit (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(dblC h 7 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(dblC h 7 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(dblC h 11 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(dblC h 11 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(dblC h 22 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(dblC h 22 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(dblC h 24 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(dblC h 24 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(dblC h 25 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(dblC h 25 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(dblC h 26 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(dblC h 26 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(dblC h 41 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(dblC h 41 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(dblC h 42 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(dblC h 42 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(dblC h 60 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(dblC h 60 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Fifth.gone h fit 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Fifth.gone h fit 2 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Fifth.gone h fit 3 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Fifth.gone h fit 4 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Fifth.gone h fit 5 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Fifth.gone h fit 6 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Fifth.gone h fit 8 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Fifth.gone h fit 9 (by decide)),by decide,by decide⟩

def code3296 : List Nat := [0x130018, 0x13c01e, 0x140020, 0x144022, 0x148024, 0x14c026, 0x150028, 0x15402a, 0x15802c, 0x164032, 0x17403a, 0x17803c, 0x17c03e, 0x180040, 0x184042, 0x188044, 0x18c046, 0x190048, 0x19404a, 0x19804c, 0x19c04e, 0x1a0050, 0x1a4052, 0x1a8054, 0x1b405a, 0x1b805c, 0x1bc05e, 0x1c0060, 0x1c4062, 0x1cc066, 0x1d0068, 0x1d406a]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3296 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3296+i.val) = code3296[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3296 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3296+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3296 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Fifth.gone h fit 10 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Fifth.gone h fit 13 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Fifth.gone h fit 14 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Fifth.gone h fit 15 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Fifth.gone h fit 16 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Fifth.gone h fit 17 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Fifth.gone h fit 18 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Fifth.gone h fit 19 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Fifth.gone h fit 20 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Fifth.gone h fit 23 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Fifth.gone h fit 27 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Fifth.gone h fit 28 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Fifth.gone h fit 29 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Fifth.gone h fit 30 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Fifth.gone h fit 31 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Fifth.gone h fit 32 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Fifth.gone h fit 33 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Fifth.gone h fit 34 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Fifth.gone h fit 35 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Fifth.gone h fit 36 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Fifth.gone h fit 37 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Fifth.gone h fit 38 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Fifth.gone h fit 39 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Fifth.gone h fit 40 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Fifth.gone h fit 43 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Fifth.gone h fit 44 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Fifth.gone h fit 45 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Fifth.gone h fit 46 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Fifth.gone h fit 47 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Fifth.gone h fit 49 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Fifth.gone h fit 50 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Fifth.gone h fit 51 (by decide)),by decide,by decide⟩

def code3328 : List Nat := [0x1d806c, 0x1dc06e, 0x1e0070, 0x1e4072, 0x1e8074, 0x1ec076, 0x1f0078, 0x1f407a, 0x1fc07e, 0x200080, 0x204082, 0x4d0248034012, 0x580248060012, 0x5a0248068012, 0x5b024806c012, 0x5c0248070012, 0x6b02480ac012, 0x6c02480b0012, 0x7e02480f8012, 0x58026806001a, 0x5a026806801a, 0x5b026806c01a, 0x5c026807001a, 0x6b02680ac01a, 0x6c02680b001a, 0x7e02680f801a, 0x5a02c0068030, 0x5b02c006c030, 0x5c02c0070030, 0x6b02c00ac030, 0x6c02c00b0030, 0x7e02c00f8030]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3328 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3328+i.val) = code3328[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3328 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3328+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3328 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Fifth.gone h fit 52 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Fifth.gone h fit 53 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Fifth.gone h fit 54 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Fifth.gone h fit 55 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Fifth.gone h fit 56 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Fifth.gone h fit 57 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Fifth.gone h fit 58 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Fifth.gone h fit 59 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Fifth.gone h fit 61 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Fifth.gone h fit 62 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Fifth.gone h fit 63 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(uniqueC h sub rfl (by decide) 7 24 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(uniqueC h sub rfl (by decide) 7 26 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(uniqueC h sub rfl (by decide) 7 42 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(uniqueC h sub rfl (by decide) 11 22 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(uniqueC h sub rfl (by decide) 11 26 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(uniqueC h sub rfl (by decide) 11 41 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(uniqueC h sub rfl (by decide) 11 42 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(uniqueC h sub rfl (by decide) 22 26 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(uniqueC h sub rfl (by decide) 22 41 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(uniqueC h sub rfl (by decide) 22 42 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),by decide,by decide⟩

def code3360 : List Nat := [0x5b02d006c034, 0x5c02d0070034, 0x6b02d00ac034, 0x6c02d00b0034, 0x7e02d00f8034, 0x5c02d8070036, 0x6b02d80ac036, 0x6c02d80b0036, 0x7e02d80f8036, 0x6b02e00ac038, 0x6c02e00b0038, 0x7e02e00f8038, 0x6c03580b0056, 0x7e03580f8056, 0x7e03600f8058, 0x24402200c, 0x244118011, 0x2800c, 0x12800c, 0x118014, 0x12808c, 0x26403200c, 0x264118019, 0x4800c, 0x14800c, 0x118024, 0x14808c, 0x2a405200c, 0x2a4118029, 0x2bc05e00c, 0x2bc11802f, 0x2d406a00c]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3360 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3360+i.val) = code3360[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3360 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3360+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3360 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(uniqueC h sub rfl (by decide) 24 25 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(uniqueC h sub rfl (by decide) 24 26 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(uniqueC h sub rfl (by decide) 24 41 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(uniqueC h sub rfl (by decide) 24 42 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(uniqueC h sub rfl (by decide) 25 42 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(uniqueC h sub rfl (by decide) 26 41 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(uniqueC h sub rfl (by decide) 26 42 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(uniqueC h sub rfl (by decide) 41 42 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(jointC h 4 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(jointC h 4 1 7 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(jointC h 4 0 8 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(jointC h 4 0 8 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(jointC h 4 1 8 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(jointC h 4 1 8 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(jointC h 4 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(jointC h 4 1 11 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(jointC h 4 0 16 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(jointC h 4 0 16 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(jointC h 4 1 16 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(jointC h 4 1 16 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(jointC h 4 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(jointC h 4 1 19 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(jointC h 4 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(jointC h 4 1 22 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(jointC h 4 0 25 0 (by decide)),by decide,by decide⟩

def code3392 : List Nat := [0x2d4118035, 0x2dc06e00c, 0x2dc118037, 0x30408200c, 0x304118041, 0x8800c, 0x18800c, 0x118044, 0x18808c, 0x32409200c, 0x324118049, 0x33409a00c, 0x33411804d, 0x33c09e00c, 0x33c11804f, 0x3540aa00c, 0x354118055, 0x35c0ae00c, 0x35c118057, 0x3840c200c, 0x384118061, 0x3c40e200c, 0x3c4118071, 0x3e40f200c, 0x3e4118079, 0x3f40fa00c, 0x3f411807d, 0x3fc0fe00c, 0x3fc11807f, 0x244028011, 0x250122011, 0x4c8244032011]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3392 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3392+i.val) = code3392[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3392 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3392+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3392 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(jointC h 4 1 25 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(jointC h 4 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(jointC h 4 1 26 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(jointC h 4 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(jointC h 4 1 31 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(jointC h 4 0 32 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(jointC h 4 0 32 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(jointC h 4 1 32 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(jointC h 4 1 32 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(jointC h 4 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(jointC h 4 1 35 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(jointC h 4 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(jointC h 4 1 37 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(jointC h 4 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(jointC h 4 1 38 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(jointC h 4 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(jointC h 4 1 41 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(jointC h 4 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(jointC h 4 1 42 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(jointC h 4 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(jointC h 4 1 47 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(jointC h 4 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(jointC h 4 1 55 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(jointC h 4 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(jointC h 4 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(jointC h 4 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(jointC h 4 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(jointC h 4 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(jointC h 4 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(jointC h 7 0 8 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(jointC h 7 0 8 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(jointC h 7 0 11 0 (by decide)),by decide,by decide⟩

def code3424 : List Nat := [0x244048011, 0x290122011, 0x548244052011, 0x57824405e011, 0x5a824406a011, 0x5b824406e011, 0x608244082011, 0x244088011, 0x310122011, 0x648244092011, 0x66824409a011, 0x67824409e011, 0x6a82440aa011, 0x6b82440ae011, 0x7082440c2011, 0x7882440e2011, 0x7c82440f2011, 0x7e82440fa011, 0x7f82440fe011, 0x264032014, 0x264128019, 0x48014, 0x148014, 0x128024, 0x148094, 0x2a4052014, 0x2a4128029, 0x2bc05e014, 0x2bc12802f, 0x2d406a014, 0x2d4128035, 0x2dc06e014]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3424 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3424+i.val) = code3424[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3424 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3424+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3424 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(jointC h 7 0 16 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(jointC h 7 0 16 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(jointC h 7 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(jointC h 7 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(jointC h 7 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(jointC h 7 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(jointC h 7 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(jointC h 7 0 32 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(jointC h 7 0 32 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(jointC h 7 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(jointC h 7 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(jointC h 7 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(jointC h 7 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(jointC h 7 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(jointC h 7 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(jointC h 7 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(jointC h 7 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(jointC h 7 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(jointC h 7 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(jointC h 8 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(jointC h 8 1 11 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(jointC h 8 0 16 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(jointC h 8 0 16 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(jointC h 8 1 16 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(jointC h 8 1 16 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(jointC h 8 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(jointC h 8 1 19 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(jointC h 8 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(jointC h 8 1 22 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(jointC h 8 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(jointC h 8 1 25 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(jointC h 8 0 26 0 (by decide)),by decide,by decide⟩

def code3456 : List Nat := [0x2dc128037, 0x304082014, 0x304128041, 0x88014, 0x188014, 0x128044, 0x188094, 0x324092014, 0x324128049, 0x33409a014, 0x33412804d, 0x33c09e014, 0x33c12804f, 0x3540aa014, 0x354128055, 0x35c0ae014, 0x35c128057, 0x3840c2014, 0x384128061, 0x3c40e2014, 0x3c4128071, 0x3e40f2014, 0x3e4128079, 0x3f40fa014, 0x3f412807d, 0x3fc0fe014, 0x3fc12807f, 0x264048019, 0x290132019, 0x548264052019, 0x57826405e019, 0x5a826406a019]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3456 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3456+i.val) = code3456[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3456 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3456+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3456 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(jointC h 8 1 26 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(jointC h 8 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(jointC h 8 1 31 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(jointC h 8 0 32 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(jointC h 8 0 32 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(jointC h 8 1 32 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(jointC h 8 1 32 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(jointC h 8 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(jointC h 8 1 35 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(jointC h 8 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(jointC h 8 1 37 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(jointC h 8 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(jointC h 8 1 38 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(jointC h 8 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(jointC h 8 1 41 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(jointC h 8 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(jointC h 8 1 42 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(jointC h 8 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(jointC h 8 1 47 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(jointC h 8 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(jointC h 8 1 55 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(jointC h 8 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(jointC h 8 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(jointC h 8 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(jointC h 8 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(jointC h 8 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(jointC h 8 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(jointC h 11 0 16 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(jointC h 11 0 16 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(jointC h 11 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(jointC h 11 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(jointC h 11 0 25 0 (by decide)),by decide,by decide⟩

def code3488 : List Nat := [0x5b826406e019, 0x608264082019, 0x264088019, 0x310132019, 0x648264092019, 0x66826409a019, 0x67826409e019, 0x6a82640aa019, 0x6b82640ae019, 0x7082640c2019, 0x7882640e2019, 0x7c82640f2019, 0x7e82640fa019, 0x7f82640fe019, 0x2a4052024, 0x2a4148029, 0x2bc05e024, 0x2bc14802f, 0x2d406a024, 0x2d4148035, 0x2dc06e024, 0x2dc148037, 0x304082024, 0x304148041, 0x88024, 0x188024, 0x148044, 0x324092024, 0x324148049, 0x33409a024, 0x33414804d, 0x33c09e024]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3488 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3488+i.val) = code3488[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3488 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3488+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3488 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(jointC h 11 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(jointC h 11 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(jointC h 11 0 32 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(jointC h 11 0 32 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(jointC h 11 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(jointC h 11 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(jointC h 11 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(jointC h 11 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(jointC h 11 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(jointC h 11 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(jointC h 11 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(jointC h 11 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(jointC h 11 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(jointC h 11 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(jointC h 16 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(jointC h 16 1 19 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(jointC h 16 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(jointC h 16 1 22 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(jointC h 16 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(jointC h 16 1 25 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(jointC h 16 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(jointC h 16 1 26 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(jointC h 16 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(jointC h 16 1 31 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(jointC h 16 0 32 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(jointC h 16 0 32 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(jointC h 16 1 32 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(jointC h 16 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(jointC h 16 1 35 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(jointC h 16 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(jointC h 16 1 37 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(jointC h 16 0 38 0 (by decide)),by decide,by decide⟩

def code3520 : List Nat := [0x33c14804f, 0x3540aa024, 0x354148055, 0x35c0ae024, 0x35c148057, 0x3840c2024, 0x384148061, 0x3c40e2024, 0x3c4148071, 0x3e40f2024, 0x3e4148079, 0x3f40fa024, 0x3f414807d, 0x3fc0fe024, 0x3fc14807f, 0x5782a405e029, 0x5a82a406a029, 0x5b82a406e029, 0x6082a4082029, 0x2a4088029, 0x310152029, 0x6482a4092029, 0x6682a409a029, 0x6782a409e029, 0x6a82a40aa029, 0x6b82a40ae029, 0x7082a40c2029, 0x7882a40e2029, 0x7c82a40f2029, 0x7e82a40fa029, 0x7f82a40fe029, 0x5a82bc06a02f]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3520 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3520+i.val) = code3520[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3520 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3520+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3520 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(jointC h 16 1 38 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(jointC h 16 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(jointC h 16 1 41 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(jointC h 16 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(jointC h 16 1 42 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(jointC h 16 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(jointC h 16 1 47 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(jointC h 16 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(jointC h 16 1 55 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(jointC h 16 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(jointC h 16 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(jointC h 16 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(jointC h 16 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(jointC h 16 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(jointC h 16 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(jointC h 19 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(jointC h 19 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(jointC h 19 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(jointC h 19 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(jointC h 19 0 32 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(jointC h 19 0 32 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(jointC h 19 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(jointC h 19 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(jointC h 19 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(jointC h 19 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(jointC h 19 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(jointC h 19 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(jointC h 19 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(jointC h 19 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(jointC h 19 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(jointC h 19 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(jointC h 22 0 25 0 (by decide)),by decide,by decide⟩

def code3552 : List Nat := [0x5b82bc06e02f, 0x6082bc08202f, 0x2bc08802f, 0x31015e02f, 0x6482bc09202f, 0x6682bc09a02f, 0x6782bc09e02f, 0x6a82bc0aa02f, 0x6b82bc0ae02f, 0x7082bc0c202f, 0x7882bc0e202f, 0x7c82bc0f202f, 0x7e82bc0fa02f, 0x7f82bc0fe02f, 0x5b82d406e035, 0x6082d4082035, 0x2d4088035, 0x31016a035, 0x6482d4092035, 0x6682d409a035, 0x6782d409e035, 0x6a82d40aa035, 0x6b82d40ae035, 0x7082d40c2035, 0x7882d40e2035, 0x7c82d40f2035, 0x7e82d40fa035, 0x7f82d40fe035, 0x6082dc082037, 0x2dc088037, 0x31016e037, 0x6482dc092037]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3552 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3552+i.val) = code3552[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3552 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3552+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3552 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(jointC h 22 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(jointC h 22 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(jointC h 22 0 32 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(jointC h 22 0 32 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(jointC h 22 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(jointC h 22 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(jointC h 22 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(jointC h 22 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(jointC h 22 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(jointC h 22 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(jointC h 22 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(jointC h 22 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(jointC h 22 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(jointC h 22 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(jointC h 25 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(jointC h 25 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(jointC h 25 0 32 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(jointC h 25 0 32 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(jointC h 25 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(jointC h 25 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(jointC h 25 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(jointC h 25 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(jointC h 25 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(jointC h 25 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(jointC h 25 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(jointC h 25 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(jointC h 25 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(jointC h 25 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(jointC h 26 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(jointC h 26 0 32 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(jointC h 26 0 32 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(jointC h 26 0 35 0 (by decide)),by decide,by decide⟩

def code3584 : List Nat := [0x6682dc09a037, 0x6782dc09e037, 0x6a82dc0aa037, 0x6b82dc0ae037, 0x7082dc0c2037, 0x7882dc0e2037, 0x7c82dc0f2037, 0x7e82dc0fa037, 0x7f82dc0fe037, 0x304088041, 0x310182041, 0x648304092041, 0x66830409a041, 0x67830409e041, 0x6a83040aa041, 0x6b83040ae041, 0x7083040c2041, 0x7883040e2041, 0x7c83040f2041, 0x7e83040fa041, 0x7f83040fe041, 0x324092044, 0x324188049, 0x33409a044, 0x33418804d, 0x33c09e044, 0x33c18804f, 0x3540aa044, 0x354188055, 0x35c0ae044, 0x35c188057, 0x3840c2044]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3584 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3584+i.val) = code3584[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3584 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3584+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3584 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(jointC h 26 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(jointC h 26 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(jointC h 26 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(jointC h 26 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(jointC h 26 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(jointC h 26 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(jointC h 26 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(jointC h 26 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(jointC h 26 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(jointC h 31 0 32 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(jointC h 31 0 32 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(jointC h 31 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(jointC h 31 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(jointC h 31 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(jointC h 31 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(jointC h 31 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(jointC h 31 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(jointC h 31 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(jointC h 31 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(jointC h 31 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(jointC h 31 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(jointC h 32 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(jointC h 32 1 35 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(jointC h 32 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(jointC h 32 1 37 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(jointC h 32 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(jointC h 32 1 38 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(jointC h 32 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(jointC h 32 1 41 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(jointC h 32 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(jointC h 32 1 42 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(jointC h 32 0 47 0 (by decide)),by decide,by decide⟩

def code3616 : List Nat := [0x384188061, 0x3c40e2044, 0x3c4188071, 0x3e40f2044, 0x3e4188079, 0x3f40fa044, 0x3f418807d, 0x3fc0fe044, 0x3fc18807f, 0x66832409a049, 0x67832409e049, 0x6a83240aa049, 0x6b83240ae049, 0x7083240c2049, 0x7883240e2049, 0x7c83240f2049, 0x7e83240fa049, 0x7f83240fe049, 0x67833409e04d, 0x6a83340aa04d, 0x6b83340ae04d, 0x7083340c204d, 0x7883340e204d, 0x7c83340f204d, 0x7e83340fa04d, 0x7f83340fe04d, 0x6a833c0aa04f, 0x6b833c0ae04f, 0x70833c0c204f, 0x78833c0e204f, 0x7c833c0f204f, 0x7e833c0fa04f]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3616 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3616+i.val) = code3616[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3616 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3616+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3616 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(jointC h 32 1 47 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(jointC h 32 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(jointC h 32 1 55 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(jointC h 32 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(jointC h 32 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(jointC h 32 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(jointC h 32 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(jointC h 32 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(jointC h 32 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(jointC h 35 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(jointC h 35 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(jointC h 35 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(jointC h 35 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(jointC h 35 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(jointC h 35 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(jointC h 35 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(jointC h 35 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(jointC h 35 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(jointC h 37 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(jointC h 37 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(jointC h 37 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(jointC h 37 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(jointC h 37 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(jointC h 37 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(jointC h 37 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(jointC h 37 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(jointC h 38 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(jointC h 38 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(jointC h 38 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(jointC h 38 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(jointC h 38 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(jointC h 38 0 61 0 (by decide)),by decide,by decide⟩

def code3648 : List Nat := [0x7f833c0fe04f, 0x6b83540ae055, 0x7083540c2055, 0x7883540e2055, 0x7c83540f2055, 0x7e83540fa055, 0x7f83540fe055, 0x70835c0c2057, 0x78835c0e2057, 0x7c835c0f2057, 0x7e835c0fa057, 0x7f835c0fe057, 0x7883840e2061, 0x7c83840f2061, 0x7e83840fa061, 0x7f83840fe061, 0x7c83c40f2071, 0x7e83c40fa071, 0x7f83c40fe071, 0x7e83e40fa079, 0x7f83e40fe079, 0x7f83f40fe07d, 0x21008c, 0x22400c, 0x22408c, 0x23400c, 0x23408c, 0x23c08c, 0x25400c, 0x25408c, 0x25c00c, 0x25c08c]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3648 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3648+i.val) = code3648[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3648 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3648+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3648 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(jointC h 38 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(jointC h 41 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(jointC h 41 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(jointC h 41 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(jointC h 41 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(jointC h 41 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(jointC h 41 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(jointC h 42 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(jointC h 42 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(jointC h 42 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(jointC h 42 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(jointC h 42 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(jointC h 47 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(jointC h 47 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(jointC h 47 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(jointC h 47 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(jointC h 55 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(jointC h 55 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(jointC h 55 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(jointC h 59 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(jointC h 59 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(jointC h 61 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 4 1 2 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 4 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 4 1 7 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 4 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 4 1 11 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 4 1 13 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 4 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 4 1 19 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 4 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 4 1 21 0 (by decide)),by decide,by decide⟩

def code3680 : List Nat := [0x26000c, 0x26008c, 0x26c00c, 0x26c08c, 0x27000c, 0x27008c, 0x28400c, 0x28408c, 0x29400c, 0x29408c, 0x29c00c, 0x29c08c, 0x2a000c, 0x2a008c, 0x2ac00c, 0x2ac08c, 0x2b000c, 0x2b008c, 0x2c400c, 0x2c408c, 0x2e400c, 0x2e408c, 0x2f400c, 0x2f408c, 0x2fc00c, 0x2fc08c, 0x30000c, 0x30008c, 0x32400c, 0x32408c, 0x33400c, 0x33408c]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3680 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3680+i.val) = code3680[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3680 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3680+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3680 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 4 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 4 1 22 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 4 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 4 1 25 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 4 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 4 1 26 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 4 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 4 1 31 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 4 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 4 1 35 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 4 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 4 1 37 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 4 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 4 1 38 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 4 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 4 1 41 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 4 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 4 1 42 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 4 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 4 1 47 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 4 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 4 1 55 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 4 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 4 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 4 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 4 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 4 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 4 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 4 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 4 1 7 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 4 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 4 1 11 1 (by decide)),by decide,by decide⟩

def code3712 : List Nat := [0x35400c, 0x35408c, 0x35c08c, 0x36000c, 0x36008c, 0x36c00c, 0x36c08c, 0x37000c, 0x37008c, 0x38400c, 0x38408c, 0x39400c, 0x39408c, 0x39c00c, 0x39c08c, 0x3a000c, 0x3a008c, 0x3ac00c, 0x3ac08c, 0x3b000c, 0x3b008c, 0x3c400c, 0x3c408c, 0x3e400c, 0x3e408c, 0x3f400c, 0x3f408c, 0x3fc00c, 0x3fc08c, 0x40000c, 0x40008c, 0x418122011]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3712 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3712+i.val) = code3712[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3712 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3712+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3712 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 4 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 4 1 19 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 4 1 21 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 4 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 4 1 22 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 4 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 4 1 25 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 4 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 4 1 26 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 4 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 4 1 31 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 4 0 35 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 4 1 35 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 4 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 4 1 37 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 4 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 4 1 38 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 4 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 4 1 41 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 4 0 42 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 4 1 42 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 4 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 4 1 47 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 4 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 4 1 55 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 4 0 59 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 4 1 59 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 4 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 4 1 61 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 4 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 4 1 62 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 7 0 1 0 (by decide)),by decide,by decide⟩

def code3744 : List Nat := [0x420122011, 0x448122011, 0x468122011, 0x478122011, 0x480122011, 0x4a8122011, 0x4b8122011, 0x4c0122011, 0x4d8122011, 0x4e0122011, 0x4f0122011, 0x508122011, 0x528122011, 0x538122011, 0x540122011, 0x558122011, 0x560122011, 0x570122011, 0x588122011, 0x598122011, 0x5a0122011, 0x5b0122011, 0x5c8122011, 0x5e8122011, 0x5f8122011, 0x600122011, 0x618122011, 0x620122011, 0x668122011, 0x678122011, 0x680122011, 0x6a8122011]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3744 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3744+i.val) = code3744[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3744 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3744+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3744 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 7 0 2 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 7 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 7 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 7 0 13 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 7 0 14 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 7 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 7 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 7 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 7 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 7 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 7 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 7 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 7 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 7 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 7 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 7 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 7 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 7 0 44 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 7 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 7 0 49 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 7 0 50 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 7 0 52 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 7 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 7 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 7 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 7 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 7 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 7 0 2 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 7 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 7 0 13 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 7 0 14 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 7 0 19 1 (by decide)),by decide,by decide⟩

def code3776 : List Nat := [0x6b8122011, 0x6c0122011, 0x6d8122011, 0x6e0122011, 0x6f0122011, 0x708122011, 0x728122011, 0x738122011, 0x740122011, 0x758122011, 0x760122011, 0x788122011, 0x798122011, 0x7a0122011, 0x7b0122011, 0x7c8122011, 0x7d0122011, 0x7e8122011, 0x7f8122011, 0x800122011, 0x20c094, 0x210094, 0x224014, 0x224094, 0x234014, 0x234094, 0x23c094, 0x240094, 0x254014, 0x254094, 0x25c014, 0x25c094]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3776 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3776+i.val) = code3776[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3776 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3776+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3776 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 7 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 7 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 7 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 7 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 7 0 28 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 7 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 7 0 35 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 7 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 7 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 7 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 7 0 42 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 7 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 7 0 49 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 7 0 50 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 7 0 52 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 7 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 7 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 7 0 59 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 7 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 7 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 8 1 1 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 8 1 2 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 8 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 8 1 7 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 8 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 8 1 11 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 8 1 13 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 8 1 14 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 8 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 8 1 19 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 8 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 8 1 21 0 (by decide)),by decide,by decide⟩

def code3808 : List Nat := [0x260014, 0x260094, 0x26c014, 0x26c094, 0x270014, 0x270094, 0x278094, 0x284014, 0x284094, 0x294014, 0x294094, 0x29c014, 0x29c094, 0x2a0014, 0x2a0094, 0x2ac014, 0x2ac094, 0x2b0014, 0x2b0094, 0x2c4014, 0x2c4094, 0x2cc014, 0x2cc094, 0x2e4014, 0x2e4094, 0x2e8014, 0x2e8094, 0x2f4014, 0x2f4094, 0x2fc014, 0x2fc094, 0x300014]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3808 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3808+i.val) = code3808[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3808 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3808+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3808 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 8 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 8 1 22 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 8 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 8 1 25 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 8 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 8 1 26 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 8 1 28 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 8 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 8 1 31 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 8 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 8 1 35 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 8 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 8 1 37 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 8 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 8 1 38 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 8 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 8 1 41 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 8 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 8 1 42 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 8 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 8 1 47 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 8 0 49 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 8 1 49 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 8 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 8 1 55 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 8 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 8 1 56 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 8 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 8 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 8 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 8 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 8 0 62 0 (by decide)),by decide,by decide⟩

def code3840 : List Nat := [0x300094, 0x30c014, 0x324014, 0x324094, 0x334014, 0x334094, 0x33c014, 0x340014, 0x354014, 0x354094, 0x35c014, 0x35c094, 0x360014, 0x360094, 0x36c014, 0x36c094, 0x370014, 0x370094, 0x378014, 0x384014, 0x384094, 0x394014, 0x394094, 0x39c014, 0x39c094, 0x3a0014, 0x3a0094, 0x3ac014, 0x3ac094, 0x3b0014, 0x3b0094, 0x3c4014]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3840 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3840+i.val) = code3840[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3840 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3840+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3840 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 8 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 8 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 8 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 8 1 7 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 8 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 8 1 11 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 8 0 13 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 8 0 14 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 8 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 8 1 19 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 8 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 8 1 21 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 8 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 8 1 22 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 8 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 8 1 25 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 8 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 8 1 26 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 8 0 28 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 8 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 8 1 31 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 8 0 35 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 8 1 35 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 8 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 8 1 37 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 8 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 8 1 38 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 8 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 8 1 41 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 8 0 42 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 8 1 42 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 8 0 47 1 (by decide)),by decide,by decide⟩

def code3872 : List Nat := [0x3c4094, 0x3cc014, 0x3d8014, 0x3e4014, 0x3e4094, 0x3f4014, 0x3f4094, 0x3fc014, 0x3fc094, 0x400014, 0x400094, 0x418132019, 0x420132019, 0x448132019, 0x478132019, 0x480132019, 0x4a8132019, 0x4b8132019, 0x4c0132019, 0x4d8132019, 0x4e0132019, 0x4f0132019, 0x508132019, 0x528132019, 0x538132019, 0x540132019, 0x558132019, 0x560132019, 0x570132019, 0x588132019, 0x598132019, 0x5a0132019]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3872 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3872+i.val) = code3872[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3872 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3872+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3872 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 8 1 47 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 8 0 49 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 8 0 52 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 8 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 8 1 55 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 8 0 59 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 8 1 59 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 8 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 8 1 61 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 8 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 8 1 62 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 11 0 1 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 11 0 2 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 11 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 11 0 13 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 11 0 14 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 11 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 11 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 11 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 11 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 11 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 11 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 11 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 11 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 11 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 11 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 11 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 11 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 11 0 44 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 11 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 11 0 49 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 11 0 50 0 (by decide)),by decide,by decide⟩

def code3904 : List Nat := [0x5b0132019, 0x5c8132019, 0x5d0132019, 0x5e8132019, 0x5f8132019, 0x600132019, 0x618132019, 0x620132019, 0x648132019, 0x678132019, 0x680132019, 0x6a8132019, 0x6b8132019, 0x6c0132019, 0x6d8132019, 0x6e0132019, 0x6f0132019, 0x708132019, 0x728132019, 0x738132019, 0x740132019, 0x758132019, 0x760132019, 0x788132019, 0x798132019, 0x7a0132019, 0x7b0132019, 0x7c8132019, 0x7d0132019, 0x7e8132019, 0x7f8132019, 0x800132019]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3904 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3904+i.val) = code3904[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3904 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3904+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3904 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 11 0 52 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 11 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 11 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 11 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 11 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 11 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 11 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 11 0 2 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 11 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 11 0 13 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 11 0 14 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 11 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 11 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 11 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 11 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 11 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 11 0 28 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 11 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 11 0 35 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 11 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 11 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 11 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 11 0 42 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 11 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 11 0 49 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 11 0 50 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 11 0 52 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 11 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 11 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 11 0 59 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 11 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 11 0 62 1 (by decide)),by decide,by decide⟩

def code3936 : List Nat := [0x224024, 0x2240a4, 0x234024, 0x2340a4, 0x23c0a4, 0x254024, 0x2540a4, 0x25c024, 0x25c0a4, 0x260024, 0x2600a4, 0x26c024, 0x26c0a4, 0x270024, 0x2700a4, 0x278024, 0x284024, 0x2840a4, 0x294024, 0x2940a4, 0x29c024, 0x29c0a4, 0x2a0024, 0x2a00a4, 0x2ac024, 0x2ac0a4, 0x2b0024, 0x2b00a4, 0x2c4024, 0x2c40a4, 0x2e4024, 0x2e40a4]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3936 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3936+i.val) = code3936[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3936 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3936+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3936 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 16 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 16 1 7 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 16 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 16 1 11 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 16 1 13 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 16 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 16 1 19 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 16 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 16 1 21 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 16 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 16 1 22 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 16 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 16 1 25 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 16 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 16 1 26 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 16 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 16 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 16 1 31 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 16 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 16 1 35 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 16 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 16 1 37 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 16 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 16 1 38 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 16 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 16 1 41 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 16 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 16 1 42 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 16 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 16 1 47 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 16 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 16 1 55 0 (by decide)),by decide,by decide⟩

def code3968 : List Nat := [0x2f4024, 0x2f40a4, 0x2fc024, 0x2fc0a4, 0x300024, 0x3000a4, 0x30c024, 0x324024, 0x3240a4, 0x334024, 0x3340a4, 0x354024, 0x3540a4, 0x35c024, 0x35c0a4, 0x360024, 0x3600a4, 0x36c024, 0x36c0a4, 0x370024, 0x3700a4, 0x384024, 0x3840a4, 0x394024, 0x3940a4, 0x39c024, 0x39c0a4, 0x3a0024, 0x3a00a4, 0x3ac024, 0x3ac0a4, 0x3b0024]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3968 : ∀ i : Fin 32, (Classical.choose p1221Roots) (3968+i.val) = code3968[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3968 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (3968+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3968 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 16 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 16 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 16 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 16 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 16 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 16 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 16 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 16 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 16 1 7 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 16 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 16 1 11 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 16 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 16 1 19 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 16 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 16 1 21 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 16 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 16 1 22 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 16 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 16 1 25 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 16 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 16 1 26 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 16 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 16 1 31 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 16 0 35 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 16 1 35 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 16 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 16 1 37 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 16 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 16 1 38 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 16 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 16 1 41 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 16 0 42 1 (by decide)),by decide,by decide⟩

def code4000 : List Nat := [0x3b00a4, 0x3c4024, 0x3c40a4, 0x3e4024, 0x3e40a4, 0x3f4024, 0x3f40a4, 0x3fc024, 0x3fc0a4, 0x400024, 0x4000a4, 0x418152029, 0x420152029, 0x448152029, 0x468152029, 0x478152029, 0x480152029, 0x4a8152029, 0x4b8152029, 0x4c0152029, 0x4d8152029, 0x4e0152029, 0x4f0152029, 0x508152029, 0x528152029, 0x538152029, 0x540152029, 0x558152029, 0x560152029, 0x570152029, 0x588152029, 0x598152029]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4000 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4000+i.val) = code4000[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4000 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4000+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4000 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 16 1 42 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 16 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 16 1 47 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 16 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 16 1 55 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 16 0 59 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 16 1 59 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 16 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 16 1 61 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 16 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 16 1 62 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 19 0 1 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 19 0 2 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 19 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 19 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 19 0 13 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 19 0 14 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 19 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 19 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 19 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 19 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 19 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 19 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 19 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 19 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 19 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 19 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 19 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 19 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 19 0 44 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 19 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 19 0 49 0 (by decide)),by decide,by decide⟩

def code4032 : List Nat := [0x5a0152029, 0x5b0152029, 0x5c8152029, 0x5d0152029, 0x5e8152029, 0x5f8152029, 0x600152029, 0x618152029, 0x620152029, 0x648152029, 0x668152029, 0x678152029, 0x680152029, 0x6a8152029, 0x6b8152029, 0x6c0152029, 0x6d8152029, 0x6e0152029, 0x6f0152029, 0x708152029, 0x728152029, 0x738152029, 0x740152029, 0x758152029, 0x760152029, 0x788152029, 0x798152029, 0x7a0152029, 0x7b0152029, 0x7c8152029, 0x7d0152029, 0x7e8152029]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4032 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4032+i.val) = code4032[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4032 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4032+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4032 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 19 0 50 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 19 0 52 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 19 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 19 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 19 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 19 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 19 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 19 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 19 0 2 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 19 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 19 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 19 0 13 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 19 0 14 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 19 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 19 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 19 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 19 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 19 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 19 0 28 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 19 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 19 0 35 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 19 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 19 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 19 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 19 0 42 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 19 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 19 0 49 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 19 0 50 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 19 0 52 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 19 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 19 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 19 0 59 1 (by decide)),by decide,by decide⟩

def code4064 : List Nat := [0x7f8152029, 0x800152029, 0x41815e02f, 0x42015e02f, 0x44815e02f, 0x46815e02f, 0x47815e02f, 0x4a815e02f, 0x4b815e02f, 0x4c015e02f, 0x4d815e02f, 0x4e015e02f, 0x4f015e02f, 0x50815e02f, 0x52815e02f, 0x53815e02f, 0x54015e02f, 0x55815e02f, 0x56015e02f, 0x58815e02f, 0x59815e02f, 0x5b015e02f, 0x5c815e02f, 0x5e815e02f, 0x5f815e02f, 0x60015e02f, 0x61815e02f, 0x64815e02f, 0x66815e02f, 0x67815e02f, 0x68015e02f, 0x6a815e02f]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4064 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4064+i.val) = code4064[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4064 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4064+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4064 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 19 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 19 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 22 0 1 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 22 0 2 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 22 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 22 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 22 0 13 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 22 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 22 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 22 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 22 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 22 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 22 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 22 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 22 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 22 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 22 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 22 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 22 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 22 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 22 0 49 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 22 0 52 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 22 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 22 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 22 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 22 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 22 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 22 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 22 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 22 0 13 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 22 0 14 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 22 0 19 1 (by decide)),by decide,by decide⟩

def code4096 : List Nat := [0x6b815e02f, 0x6d815e02f, 0x6e015e02f, 0x6f015e02f, 0x70815e02f, 0x72815e02f, 0x73815e02f, 0x74015e02f, 0x75815e02f, 0x76015e02f, 0x77015e02f, 0x78815e02f, 0x79815e02f, 0x7b015e02f, 0x7c815e02f, 0x7e815e02f, 0x7f815e02f, 0x80015e02f, 0x41816a035, 0x42016a035, 0x44816a035, 0x46816a035, 0x47816a035, 0x4a816a035, 0x4b816a035, 0x4c016a035, 0x4e016a035, 0x4f016a035, 0x50816a035, 0x52816a035, 0x53816a035, 0x54016a035]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4096 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4096+i.val) = code4096[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4096 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4096+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4096 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 22 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 22 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 22 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 22 0 28 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 22 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 22 0 35 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 22 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 22 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 22 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 22 0 42 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 22 0 44 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 22 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 22 0 49 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 22 0 52 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 22 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 22 0 59 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 22 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 22 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 25 0 1 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 25 0 2 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 25 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 25 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 25 0 13 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 25 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 25 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 25 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 25 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 25 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 25 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 25 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 25 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 25 0 38 0 (by decide)),by decide,by decide⟩

def code4128 : List Nat := [0x55816a035, 0x56016a035, 0x58816a035, 0x59816a035, 0x5b016a035, 0x5c816a035, 0x5e816a035, 0x5f816a035, 0x60016a035, 0x61816a035, 0x64816a035, 0x66816a035, 0x67816a035, 0x68016a035, 0x6a816a035, 0x6b816a035, 0x6c016a035, 0x6e016a035, 0x6f016a035, 0x70816a035, 0x72816a035, 0x73816a035, 0x74016a035, 0x75816a035, 0x76016a035, 0x77016a035, 0x78816a035, 0x79816a035, 0x7a016a035, 0x7b016a035, 0x7c816a035, 0x7e816a035]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4128 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4128+i.val) = code4128[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4128 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4128+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4128 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 25 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 25 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 25 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 25 0 49 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 25 0 52 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 25 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 25 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 25 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 25 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 25 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 25 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 25 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 25 0 13 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 25 0 14 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 25 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 25 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 25 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 25 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 25 0 28 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 25 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 25 0 35 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 25 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 25 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 25 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 25 0 42 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 25 0 44 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 25 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 25 0 49 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 25 0 50 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 25 0 52 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 25 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 25 0 59 1 (by decide)),by decide,by decide⟩

def code4160 : List Nat := [0x7f816a035, 0x80016a035, 0x41816e037, 0x42016e037, 0x44816e037, 0x46816e037, 0x47816e037, 0x4a816e037, 0x4b816e037, 0x4c016e037, 0x4d816e037, 0x4f016e037, 0x50816e037, 0x52816e037, 0x53816e037, 0x54016e037, 0x55816e037, 0x56016e037, 0x57016e037, 0x58816e037, 0x59816e037, 0x5a016e037, 0x5b016e037, 0x5c816e037, 0x5e816e037, 0x5f816e037, 0x60016e037, 0x61816e037, 0x62016e037, 0x64816e037, 0x66816e037, 0x67816e037]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4160 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4160+i.val) = code4160[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4160 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4160+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4160 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 25 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 25 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 26 0 1 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 26 0 2 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 26 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 26 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 26 0 13 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 26 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 26 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 26 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 26 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 26 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 26 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 26 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 26 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 26 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 26 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 26 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 26 0 44 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 26 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 26 0 49 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 26 0 50 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 26 0 52 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 26 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 26 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 26 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 26 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 26 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 26 0 2 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 26 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 26 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 26 0 13 1 (by decide)),by decide,by decide⟩

def code4192 : List Nat := [0x68016e037, 0x6a816e037, 0x6b816e037, 0x6c016e037, 0x6d816e037, 0x70816e037, 0x72816e037, 0x73816e037, 0x74016e037, 0x75816e037, 0x76016e037, 0x78816e037, 0x79816e037, 0x7b016e037, 0x7c816e037, 0x7e816e037, 0x7f816e037, 0x80016e037, 0x418182041, 0x420182041, 0x448182041, 0x468182041, 0x478182041, 0x480182041, 0x4a8182041, 0x4b8182041, 0x4c0182041, 0x4d8182041, 0x4e0182041, 0x4f0182041, 0x508182041, 0x528182041]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4192 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4192+i.val) = code4192[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4192 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4192+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4192 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 26 0 14 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 26 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 26 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 26 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 26 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 26 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 26 0 35 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 26 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 26 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 26 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 26 0 42 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 26 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 26 0 49 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 26 0 52 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 26 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 26 0 59 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 26 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 26 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 31 0 1 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 31 0 2 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 31 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 31 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 31 0 13 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 31 0 14 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 31 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 31 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 31 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 31 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 31 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 31 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 31 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 31 0 35 0 (by decide)),by decide,by decide⟩

def code4224 : List Nat := [0x538182041, 0x540182041, 0x558182041, 0x560182041, 0x570182041, 0x588182041, 0x598182041, 0x5a0182041, 0x5b0182041, 0x5c8182041, 0x5d0182041, 0x5e8182041, 0x5f8182041, 0x600182041, 0x618182041, 0x620182041, 0x648182041, 0x668182041, 0x678182041, 0x680182041, 0x6a8182041, 0x6b8182041, 0x6c0182041, 0x6d8182041, 0x6e0182041, 0x6f0182041, 0x708182041, 0x728182041, 0x738182041, 0x740182041, 0x758182041, 0x760182041]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4224 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4224+i.val) = code4224[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4224 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4224+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4224 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 31 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 31 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 31 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 31 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 31 0 44 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 31 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 31 0 49 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 31 0 50 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 31 0 52 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 31 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 31 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 31 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 31 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 31 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 31 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 31 0 2 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 31 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 31 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 31 0 13 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 31 0 14 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 31 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 31 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 31 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 31 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 31 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 31 0 28 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 31 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 31 0 35 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 31 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 31 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 31 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 31 0 42 1 (by decide)),by decide,by decide⟩

def code4256 : List Nat := [0x770182041, 0x788182041, 0x798182041, 0x7a0182041, 0x7b0182041, 0x7c8182041, 0x7d0182041, 0x7e8182041, 0x7f8182041, 0x800182041, 0x20c0c4, 0x2100c4, 0x224044, 0x2240c4, 0x234044, 0x2340c4, 0x23c0c4, 0x254044, 0x2540c4, 0x25c044, 0x260044, 0x2600c4, 0x26c044, 0x26c0c4, 0x270044, 0x2700c4, 0x284044, 0x2840c4, 0x294044, 0x2940c4, 0x29c044, 0x29c0c4]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4256 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4256+i.val) = code4256[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4256 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4256+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4256 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 31 0 44 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 31 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 31 0 49 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 31 0 50 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 31 0 52 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 31 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 31 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 31 0 59 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 31 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 31 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 32 1 1 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 32 1 2 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 32 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 32 1 7 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 32 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 32 1 11 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 32 1 13 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 32 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 32 1 19 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 32 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 32 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 32 1 22 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 32 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 32 1 25 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 32 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 32 1 26 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 32 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 32 1 31 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 32 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 32 1 35 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 32 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 32 1 37 0 (by decide)),by decide,by decide⟩

def code4288 : List Nat := [0x2a0044, 0x2a00c4, 0x2ac044, 0x2ac0c4, 0x2b0044, 0x2c4044, 0x2c40c4, 0x2e4044, 0x2e40c4, 0x2f4044, 0x2f40c4, 0x2fc044, 0x2fc0c4, 0x300044, 0x3000c4, 0x30c044, 0x324044, 0x3240c4, 0x334044, 0x3340c4, 0x354044, 0x3540c4, 0x35c0c4, 0x360044, 0x3600c4, 0x36c044, 0x36c0c4, 0x370044, 0x3700c4, 0x384044, 0x3840c4, 0x394044]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4288 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4288+i.val) = code4288[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4288 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4288+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4288 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 32 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 32 1 38 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 32 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 32 1 41 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 32 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 32 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 32 1 47 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 32 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 32 1 55 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 32 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 32 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 32 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 32 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 32 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 32 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 32 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 32 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 32 1 7 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 32 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 32 1 11 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 32 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 32 1 19 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 32 1 21 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 32 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 32 1 22 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 32 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 32 1 25 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 32 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 32 1 26 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 32 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 32 1 31 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 32 0 35 1 (by decide)),by decide,by decide⟩

def code4320 : List Nat := [0x3940c4, 0x39c044, 0x39c0c4, 0x3a0044, 0x3a00c4, 0x3ac044, 0x3ac0c4, 0x3b0044, 0x3b00c4, 0x3c4044, 0x3c40c4, 0x3e4044, 0x3e40c4, 0x3f4044, 0x3f40c4, 0x3fc044, 0x3fc0c4, 0x400044, 0x4000c4, 0x418192049, 0x420192049, 0x448192049, 0x468192049, 0x478192049, 0x480192049, 0x4a8192049, 0x4b8192049, 0x4c0192049, 0x4d8192049, 0x4e0192049, 0x4f0192049, 0x508192049]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4320 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4320+i.val) = code4320[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4320 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4320+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4320 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 32 1 35 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 32 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 32 1 37 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 32 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 32 1 38 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 32 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 32 1 41 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 32 0 42 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 32 1 42 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 32 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 32 1 47 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 32 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 32 1 55 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 32 0 59 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 32 1 59 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 32 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 32 1 61 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 32 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 32 1 62 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 35 0 1 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 35 0 2 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 35 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 35 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 35 0 13 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 35 0 14 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 35 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 35 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 35 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 35 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 35 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 35 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 35 0 31 0 (by decide)),by decide,by decide⟩

def code4352 : List Nat := [0x528192049, 0x538192049, 0x540192049, 0x558192049, 0x560192049, 0x588192049, 0x598192049, 0x5a0192049, 0x5b0192049, 0x5c8192049, 0x5d0192049, 0x5e8192049, 0x5f8192049, 0x600192049, 0x618192049, 0x620192049, 0x648192049, 0x668192049, 0x678192049, 0x680192049, 0x6a8192049, 0x6b8192049, 0x6c0192049, 0x6d8192049, 0x6e0192049, 0x6f0192049, 0x708192049, 0x738192049, 0x740192049, 0x758192049, 0x760192049, 0x770192049]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4352 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4352+i.val) = code4352[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4352 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4352+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4352 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 35 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 35 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 35 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 35 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 35 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 35 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 35 0 49 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 35 0 50 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 35 0 52 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 35 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 35 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 35 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 35 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 35 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 35 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 35 0 2 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 35 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 35 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 35 0 13 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 35 0 14 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 35 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 35 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 35 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 35 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 35 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 35 0 28 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 35 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 35 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 35 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 35 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 35 0 42 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 35 0 44 1 (by decide)),by decide,by decide⟩

def code4384 : List Nat := [0x788192049, 0x798192049, 0x7a0192049, 0x7b0192049, 0x7c8192049, 0x7d0192049, 0x7e8192049, 0x7f8192049, 0x800192049, 0x41819a04d, 0x44819a04d, 0x46819a04d, 0x47819a04d, 0x48019a04d, 0x4a819a04d, 0x4b819a04d, 0x4c019a04d, 0x4d819a04d, 0x4e019a04d, 0x4f019a04d, 0x50819a04d, 0x52819a04d, 0x54019a04d, 0x55819a04d, 0x56019a04d, 0x58819a04d, 0x59819a04d, 0x5a019a04d, 0x5b019a04d, 0x5c819a04d, 0x5e819a04d, 0x5f819a04d]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4384 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4384+i.val) = code4384[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4384 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4384+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4384 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 35 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 35 0 49 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 35 0 50 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 35 0 52 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 35 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 35 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 35 0 59 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 35 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 35 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 37 0 1 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 37 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 37 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 37 0 13 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 37 0 14 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 37 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 37 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 37 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 37 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 37 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 37 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 37 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 37 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 37 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 37 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 37 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 37 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 37 0 49 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 37 0 50 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 37 0 52 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 37 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 37 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 37 0 61 0 (by decide)),by decide,by decide⟩

def code4416 : List Nat := [0x60019a04d, 0x61819a04d, 0x62019a04d, 0x64819a04d, 0x66819a04d, 0x67819a04d, 0x68019a04d, 0x6a819a04d, 0x6b819a04d, 0x6c019a04d, 0x6d819a04d, 0x6e019a04d, 0x70819a04d, 0x72819a04d, 0x74019a04d, 0x75819a04d, 0x76019a04d, 0x78819a04d, 0x7b019a04d, 0x7c819a04d, 0x7e819a04d, 0x7f819a04d, 0x80019a04d, 0x41819e04f, 0x44819e04f, 0x46819e04f, 0x47819e04f, 0x4a819e04f, 0x4b819e04f, 0x4c019e04f, 0x4d819e04f, 0x4e019e04f]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4416 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4416+i.val) = code4416[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4416 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4416+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4416 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 37 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 37 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 37 0 2 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 37 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 37 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 37 0 13 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 37 0 14 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 37 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 37 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 37 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 37 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 37 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 37 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 37 0 35 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 37 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 37 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 37 0 42 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 37 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 37 0 52 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 37 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 37 0 59 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 37 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 37 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 38 0 1 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 38 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 38 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 38 0 13 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 38 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 38 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 38 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 38 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 38 0 26 0 (by decide)),by decide,by decide⟩

def code4448 : List Nat := [0x50819e04f, 0x52819e04f, 0x53819e04f, 0x55819e04f, 0x56019e04f, 0x58819e04f, 0x59819e04f, 0x5a019e04f, 0x5b019e04f, 0x5c819e04f, 0x5e819e04f, 0x5f819e04f, 0x60019e04f, 0x61819e04f, 0x62019e04f, 0x64819e04f, 0x66819e04f, 0x6a819e04f, 0x6b819e04f, 0x6c019e04f, 0x6d819e04f, 0x6e019e04f, 0x6f019e04f, 0x70819e04f, 0x72819e04f, 0x73819e04f, 0x74019e04f, 0x75819e04f, 0x76019e04f, 0x78819e04f, 0x79819e04f, 0x7b019e04f]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4448 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4448+i.val) = code4448[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4448 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4448+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4448 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 38 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 38 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 38 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 38 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 38 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 38 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 38 0 49 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 38 0 50 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 38 0 52 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 38 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 38 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 38 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 38 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 38 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 38 0 2 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 38 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 38 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 38 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 38 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 38 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 38 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 38 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 38 0 28 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 38 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 38 0 35 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 38 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 38 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 38 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 38 0 42 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 38 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 38 0 49 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 38 0 52 1 (by decide)),by decide,by decide⟩

def code4480 : List Nat := [0x7c819e04f, 0x7d019e04f, 0x7e819e04f, 0x7f819e04f, 0x80019e04f, 0x4181aa055, 0x4201aa055, 0x4481aa055, 0x4681aa055, 0x4781aa055, 0x4801aa055, 0x4a81aa055, 0x4b81aa055, 0x4c01aa055, 0x4d81aa055, 0x4e01aa055, 0x4f01aa055, 0x5081aa055, 0x5281aa055, 0x5381aa055, 0x5401aa055, 0x5601aa055, 0x5881aa055, 0x5981aa055, 0x5a01aa055, 0x5c81aa055, 0x5e81aa055, 0x5f81aa055, 0x6001aa055, 0x6181aa055, 0x6481aa055, 0x6681aa055]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4480 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4480+i.val) = code4480[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4480 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4480+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4480 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 38 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 38 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 38 0 59 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 38 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 38 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 41 0 1 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 41 0 2 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 41 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 41 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 41 0 13 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 41 0 14 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 41 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 41 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 41 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 41 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 41 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 41 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 41 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 41 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 41 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 41 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 41 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 41 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 41 0 49 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 41 0 50 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 41 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 41 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 41 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 41 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 41 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 41 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 41 0 11 1 (by decide)),by decide,by decide⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem range {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (j : Nat) (hl : 3008 ≤ j) (hh : j<4512) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) j)
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  by_cases e0_23 : j < 3744
  · by_cases e0_11 : j < 3360
    · by_cases e0_5 : j < 3168
      · by_cases e0_2 : j < 3072
        · by_cases e0_1 : j < 3040
          · have v := valid3008 h sub fit ⟨j-3008,by omega⟩
            rw [show 3008+(j-3008)=j by omega] at v
            exact v
          · have v := valid3040 h sub fit ⟨j-3040,by omega⟩
            rw [show 3040+(j-3040)=j by omega] at v
            exact v
        · by_cases e2_3 : j < 3104
          · have v := valid3072 h sub fit ⟨j-3072,by omega⟩
            rw [show 3072+(j-3072)=j by omega] at v
            exact v
          · by_cases e3_4 : j < 3136
            · have v := valid3104 h sub fit ⟨j-3104,by omega⟩
              rw [show 3104+(j-3104)=j by omega] at v
              exact v
            · have v := valid3136 h sub fit ⟨j-3136,by omega⟩
              rw [show 3136+(j-3136)=j by omega] at v
              exact v
      · by_cases e5_8 : j < 3264
        · by_cases e5_6 : j < 3200
          · have v := valid3168 h sub fit ⟨j-3168,by omega⟩
            rw [show 3168+(j-3168)=j by omega] at v
            exact v
          · by_cases e6_7 : j < 3232
            · have v := valid3200 h sub fit ⟨j-3200,by omega⟩
              rw [show 3200+(j-3200)=j by omega] at v
              exact v
            · have v := valid3232 h sub fit ⟨j-3232,by omega⟩
              rw [show 3232+(j-3232)=j by omega] at v
              exact v
        · by_cases e8_9 : j < 3296
          · have v := valid3264 h sub fit ⟨j-3264,by omega⟩
            rw [show 3264+(j-3264)=j by omega] at v
            exact v
          · by_cases e9_10 : j < 3328
            · have v := valid3296 h sub fit ⟨j-3296,by omega⟩
              rw [show 3296+(j-3296)=j by omega] at v
              exact v
            · have v := valid3328 h sub fit ⟨j-3328,by omega⟩
              rw [show 3328+(j-3328)=j by omega] at v
              exact v
    · by_cases e11_17 : j < 3552
      · by_cases e11_14 : j < 3456
        · by_cases e11_12 : j < 3392
          · have v := valid3360 h sub fit ⟨j-3360,by omega⟩
            rw [show 3360+(j-3360)=j by omega] at v
            exact v
          · by_cases e12_13 : j < 3424
            · have v := valid3392 h sub fit ⟨j-3392,by omega⟩
              rw [show 3392+(j-3392)=j by omega] at v
              exact v
            · have v := valid3424 h sub fit ⟨j-3424,by omega⟩
              rw [show 3424+(j-3424)=j by omega] at v
              exact v
        · by_cases e14_15 : j < 3488
          · have v := valid3456 h sub fit ⟨j-3456,by omega⟩
            rw [show 3456+(j-3456)=j by omega] at v
            exact v
          · by_cases e15_16 : j < 3520
            · have v := valid3488 h sub fit ⟨j-3488,by omega⟩
              rw [show 3488+(j-3488)=j by omega] at v
              exact v
            · have v := valid3520 h sub fit ⟨j-3520,by omega⟩
              rw [show 3520+(j-3520)=j by omega] at v
              exact v
      · by_cases e17_20 : j < 3648
        · by_cases e17_18 : j < 3584
          · have v := valid3552 h sub fit ⟨j-3552,by omega⟩
            rw [show 3552+(j-3552)=j by omega] at v
            exact v
          · by_cases e18_19 : j < 3616
            · have v := valid3584 h sub fit ⟨j-3584,by omega⟩
              rw [show 3584+(j-3584)=j by omega] at v
              exact v
            · have v := valid3616 h sub fit ⟨j-3616,by omega⟩
              rw [show 3616+(j-3616)=j by omega] at v
              exact v
        · by_cases e20_21 : j < 3680
          · have v := valid3648 h sub fit ⟨j-3648,by omega⟩
            rw [show 3648+(j-3648)=j by omega] at v
            exact v
          · by_cases e21_22 : j < 3712
            · have v := valid3680 h sub fit ⟨j-3680,by omega⟩
              rw [show 3680+(j-3680)=j by omega] at v
              exact v
            · have v := valid3712 h sub fit ⟨j-3712,by omega⟩
              rw [show 3712+(j-3712)=j by omega] at v
              exact v
  · by_cases e23_35 : j < 4128
    · by_cases e23_29 : j < 3936
      · by_cases e23_26 : j < 3840
        · by_cases e23_24 : j < 3776
          · have v := valid3744 h sub fit ⟨j-3744,by omega⟩
            rw [show 3744+(j-3744)=j by omega] at v
            exact v
          · by_cases e24_25 : j < 3808
            · have v := valid3776 h sub fit ⟨j-3776,by omega⟩
              rw [show 3776+(j-3776)=j by omega] at v
              exact v
            · have v := valid3808 h sub fit ⟨j-3808,by omega⟩
              rw [show 3808+(j-3808)=j by omega] at v
              exact v
        · by_cases e26_27 : j < 3872
          · have v := valid3840 h sub fit ⟨j-3840,by omega⟩
            rw [show 3840+(j-3840)=j by omega] at v
            exact v
          · by_cases e27_28 : j < 3904
            · have v := valid3872 h sub fit ⟨j-3872,by omega⟩
              rw [show 3872+(j-3872)=j by omega] at v
              exact v
            · have v := valid3904 h sub fit ⟨j-3904,by omega⟩
              rw [show 3904+(j-3904)=j by omega] at v
              exact v
      · by_cases e29_32 : j < 4032
        · by_cases e29_30 : j < 3968
          · have v := valid3936 h sub fit ⟨j-3936,by omega⟩
            rw [show 3936+(j-3936)=j by omega] at v
            exact v
          · by_cases e30_31 : j < 4000
            · have v := valid3968 h sub fit ⟨j-3968,by omega⟩
              rw [show 3968+(j-3968)=j by omega] at v
              exact v
            · have v := valid4000 h sub fit ⟨j-4000,by omega⟩
              rw [show 4000+(j-4000)=j by omega] at v
              exact v
        · by_cases e32_33 : j < 4064
          · have v := valid4032 h sub fit ⟨j-4032,by omega⟩
            rw [show 4032+(j-4032)=j by omega] at v
            exact v
          · by_cases e33_34 : j < 4096
            · have v := valid4064 h sub fit ⟨j-4064,by omega⟩
              rw [show 4064+(j-4064)=j by omega] at v
              exact v
            · have v := valid4096 h sub fit ⟨j-4096,by omega⟩
              rw [show 4096+(j-4096)=j by omega] at v
              exact v
    · by_cases e35_41 : j < 4320
      · by_cases e35_38 : j < 4224
        · by_cases e35_36 : j < 4160
          · have v := valid4128 h sub fit ⟨j-4128,by omega⟩
            rw [show 4128+(j-4128)=j by omega] at v
            exact v
          · by_cases e36_37 : j < 4192
            · have v := valid4160 h sub fit ⟨j-4160,by omega⟩
              rw [show 4160+(j-4160)=j by omega] at v
              exact v
            · have v := valid4192 h sub fit ⟨j-4192,by omega⟩
              rw [show 4192+(j-4192)=j by omega] at v
              exact v
        · by_cases e38_39 : j < 4256
          · have v := valid4224 h sub fit ⟨j-4224,by omega⟩
            rw [show 4224+(j-4224)=j by omega] at v
            exact v
          · by_cases e39_40 : j < 4288
            · have v := valid4256 h sub fit ⟨j-4256,by omega⟩
              rw [show 4256+(j-4256)=j by omega] at v
              exact v
            · have v := valid4288 h sub fit ⟨j-4288,by omega⟩
              rw [show 4288+(j-4288)=j by omega] at v
              exact v
      · by_cases e41_44 : j < 4416
        · by_cases e41_42 : j < 4352
          · have v := valid4320 h sub fit ⟨j-4320,by omega⟩
            rw [show 4320+(j-4320)=j by omega] at v
            exact v
          · by_cases e42_43 : j < 4384
            · have v := valid4352 h sub fit ⟨j-4352,by omega⟩
              rw [show 4352+(j-4352)=j by omega] at v
              exact v
            · have v := valid4384 h sub fit ⟨j-4384,by omega⟩
              rw [show 4384+(j-4384)=j by omega] at v
              exact v
        · by_cases e44_45 : j < 4448
          · have v := valid4416 h sub fit ⟨j-4416,by omega⟩
            rw [show 4416+(j-4416)=j by omega] at v
            exact v
          · by_cases e45_46 : j < 4480
            · have v := valid4448 h sub fit ⟨j-4448,by omega⟩
              rw [show 4448+(j-4448)=j by omega] at v
              exact v
            · have v := valid4480 h sub fit ⟨j-4480,by omega⟩
              rw [show 4480+(j-4480)=j by omega] at v
              exact v

end P1221CollectivePhysical

open Wedge Q7.FiveReach CertFive
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R2_H2_R1.H3 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R2_H2_R1.H3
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

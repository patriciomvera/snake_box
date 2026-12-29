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

def code4512 : List Nat := [0x6781aa055, 0x6801aa055, 0x6a81aa055, 0x6b81aa055, 0x6c01aa055, 0x6d81aa055, 0x6e01aa055, 0x6f01aa055, 0x7081aa055, 0x7281aa055, 0x7381aa055, 0x7401aa055, 0x7601aa055, 0x7881aa055, 0x7981aa055, 0x7a01aa055, 0x7b01aa055, 0x7c81aa055, 0x7e81aa055, 0x7f81aa055, 0x8001aa055, 0x4181ae057, 0x4201ae057, 0x4481ae057, 0x4681ae057, 0x4a81ae057, 0x4b81ae057, 0x4c01ae057, 0x4d81ae057, 0x4e01ae057, 0x4f01ae057, 0x5081ae057]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4512 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4512+i.val) = code4512[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4512 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4512+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4512 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 41 0 13 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 41 0 14 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 41 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 41 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 41 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 41 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 41 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 41 0 28 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 41 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 41 0 35 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 41 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 41 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 41 0 42 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 41 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 41 0 49 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 41 0 50 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 41 0 52 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 41 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 41 0 59 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 41 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 41 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 42 0 1 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 42 0 2 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 42 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 42 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 42 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 42 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 42 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 42 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 42 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 42 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 42 0 31 0 (by decide)),by decide,by decide⟩

def code4544 : List Nat := [0x5281ae057, 0x5381ae057, 0x5401ae057, 0x5581ae057, 0x5881ae057, 0x5c81ae057, 0x5e81ae057, 0x5f81ae057, 0x6001ae057, 0x6181ae057, 0x6481ae057, 0x6681ae057, 0x6a81ae057, 0x6b81ae057, 0x6c01ae057, 0x6d81ae057, 0x6e01ae057, 0x7081ae057, 0x7281ae057, 0x7381ae057, 0x7401ae057, 0x7581ae057, 0x7881ae057, 0x7981ae057, 0x7c81ae057, 0x7e81ae057, 0x7f81ae057, 0x8001ae057, 0x4181c2061, 0x4201c2061, 0x4481c2061, 0x4681c2061]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4544 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4544+i.val) = code4544[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4544 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4544+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4544 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 42 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 42 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 42 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 42 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 42 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 42 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 42 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 42 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 42 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 42 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 42 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 42 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 42 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 42 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 42 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 42 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 42 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 42 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 42 0 35 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 42 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 42 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 42 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 42 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 42 0 49 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 42 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 42 0 59 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 42 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 42 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 47 0 1 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 47 0 2 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 47 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 47 0 11 0 (by decide)),by decide,by decide⟩

def code4576 : List Nat := [0x4781c2061, 0x4801c2061, 0x4a81c2061, 0x4b81c2061, 0x4c01c2061, 0x4d81c2061, 0x4e01c2061, 0x4f01c2061, 0x5081c2061, 0x5281c2061, 0x5381c2061, 0x5401c2061, 0x5581c2061, 0x5601c2061, 0x5701c2061, 0x5981c2061, 0x5a01c2061, 0x5b01c2061, 0x5c81c2061, 0x5d01c2061, 0x5e81c2061, 0x5f81c2061, 0x6001c2061, 0x6181c2061, 0x6201c2061, 0x6481c2061, 0x6681c2061, 0x6781c2061, 0x6801c2061, 0x6a81c2061, 0x6b81c2061, 0x6c01c2061]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4576 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4576+i.val) = code4576[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4576 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4576+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4576 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 47 0 13 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 47 0 14 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 47 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 47 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 47 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 47 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 47 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 47 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 47 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 47 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 47 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 47 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 47 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 47 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 47 0 44 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 47 0 49 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 47 0 50 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 47 0 52 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 47 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 47 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 47 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 47 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 47 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 47 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 47 0 2 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 47 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 47 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 47 0 13 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 47 0 14 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 47 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 47 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 47 0 22 1 (by decide)),by decide,by decide⟩

def code4608 : List Nat := [0x6d81c2061, 0x6e01c2061, 0x6f01c2061, 0x7081c2061, 0x7281c2061, 0x7381c2061, 0x7401c2061, 0x7581c2061, 0x7601c2061, 0x7701c2061, 0x7881c2061, 0x7981c2061, 0x7a01c2061, 0x7b01c2061, 0x7c81c2061, 0x7d01c2061, 0x7e81c2061, 0x7f81c2061, 0x8001c2061, 0x4181e2071, 0x4201e2071, 0x4481e2071, 0x4681e2071, 0x4781e2071, 0x4801e2071, 0x4a81e2071, 0x4b81e2071, 0x4c01e2071, 0x4d81e2071, 0x4e01e2071, 0x4f01e2071, 0x5081e2071]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4608 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4608+i.val) = code4608[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4608 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4608+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4608 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 47 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 47 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 47 0 28 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 47 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 47 0 35 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 47 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 47 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 47 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 47 0 42 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 47 0 44 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 47 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 47 0 49 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 47 0 50 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 47 0 52 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 47 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 47 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 47 0 59 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 47 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 47 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 55 0 1 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 55 0 2 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 55 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 55 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 55 0 13 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 55 0 14 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 55 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 55 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 55 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 55 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 55 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 55 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 55 0 31 0 (by decide)),by decide,by decide⟩

def code4640 : List Nat := [0x5281e2071, 0x5381e2071, 0x5401e2071, 0x5581e2071, 0x5601e2071, 0x5701e2071, 0x5881e2071, 0x5981e2071, 0x5a01e2071, 0x5b01e2071, 0x5c81e2071, 0x5d01e2071, 0x5e81e2071, 0x5f81e2071, 0x6001e2071, 0x6181e2071, 0x6201e2071, 0x6481e2071, 0x6681e2071, 0x6781e2071, 0x6801e2071, 0x6a81e2071, 0x6b81e2071, 0x6c01e2071, 0x6d81e2071, 0x6e01e2071, 0x6f01e2071, 0x7081e2071, 0x7281e2071, 0x7381e2071, 0x7401e2071, 0x7581e2071]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4640 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4640+i.val) = code4640[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4640 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4640+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4640 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 55 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 55 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 55 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 55 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 55 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 55 0 44 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 55 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 55 0 49 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 55 0 50 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 55 0 52 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 55 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 55 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 55 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 55 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 55 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 55 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 55 0 2 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 55 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 55 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 55 0 13 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 55 0 14 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 55 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 55 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 55 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 55 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 55 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 55 0 28 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 55 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 55 0 35 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 55 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 55 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 55 0 41 1 (by decide)),by decide,by decide⟩

def code4672 : List Nat := [0x7601e2071, 0x7701e2071, 0x7881e2071, 0x7981e2071, 0x7a01e2071, 0x7b01e2071, 0x7c81e2071, 0x7d01e2071, 0x7e81e2071, 0x7f81e2071, 0x8001e2071, 0x4181f2079, 0x4201f2079, 0x4481f2079, 0x4681f2079, 0x4781f2079, 0x4801f2079, 0x4a81f2079, 0x4b81f2079, 0x4c01f2079, 0x4d81f2079, 0x4e01f2079, 0x4f01f2079, 0x5081f2079, 0x5281f2079, 0x5381f2079, 0x5401f2079, 0x5581f2079, 0x5601f2079, 0x5701f2079, 0x5881f2079, 0x5981f2079]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4672 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4672+i.val) = code4672[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4672 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4672+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4672 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 55 0 42 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 55 0 44 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 55 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 55 0 49 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 55 0 50 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 55 0 52 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 55 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 55 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 55 0 59 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 55 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 55 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 59 0 1 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 59 0 2 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 59 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 59 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 59 0 13 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 59 0 14 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 59 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 59 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 59 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 59 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 59 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 59 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 59 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 59 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 59 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 59 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 59 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 59 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 59 0 44 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 59 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 59 0 49 0 (by decide)),by decide,by decide⟩

def code4704 : List Nat := [0x5a01f2079, 0x5b01f2079, 0x5c81f2079, 0x5d01f2079, 0x5e81f2079, 0x5f81f2079, 0x6001f2079, 0x6181f2079, 0x6201f2079, 0x6481f2079, 0x6681f2079, 0x6781f2079, 0x6801f2079, 0x6a81f2079, 0x6b81f2079, 0x6c01f2079, 0x6d81f2079, 0x6e01f2079, 0x6f01f2079, 0x7081f2079, 0x7281f2079, 0x7381f2079, 0x7401f2079, 0x7581f2079, 0x7601f2079, 0x7701f2079, 0x7881f2079, 0x7981f2079, 0x7a01f2079, 0x7b01f2079, 0x7c81f2079, 0x7d01f2079]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4704 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4704+i.val) = code4704[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4704 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4704+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4704 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 59 0 50 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 59 0 52 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 59 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 59 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 59 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 59 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 59 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 59 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 59 0 2 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 59 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 59 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 59 0 13 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 59 0 14 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 59 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 59 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 59 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 59 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 59 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 59 0 28 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 59 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 59 0 35 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 59 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 59 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 59 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 59 0 42 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 59 0 44 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 59 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 59 0 49 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 59 0 50 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 59 0 52 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 59 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 59 0 56 1 (by decide)),by decide,by decide⟩

def code4736 : List Nat := [0x7f81f2079, 0x8001f2079, 0x4181fa07d, 0x4201fa07d, 0x4481fa07d, 0x4681fa07d, 0x4781fa07d, 0x4801fa07d, 0x4a81fa07d, 0x4b81fa07d, 0x4c01fa07d, 0x4d81fa07d, 0x4e01fa07d, 0x4f01fa07d, 0x5081fa07d, 0x5281fa07d, 0x5381fa07d, 0x5401fa07d, 0x5581fa07d, 0x5601fa07d, 0x5701fa07d, 0x5881fa07d, 0x5981fa07d, 0x5a01fa07d, 0x5b01fa07d, 0x5c81fa07d, 0x5d01fa07d, 0x5e81fa07d, 0x6001fa07d, 0x6181fa07d, 0x6201fa07d, 0x6481fa07d]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4736 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4736+i.val) = code4736[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4736 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4736+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4736 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 59 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 59 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 61 0 1 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 61 0 2 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 61 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 61 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 61 0 13 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 61 0 14 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 61 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 61 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 61 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 61 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 61 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 61 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 61 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 61 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 61 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 61 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 61 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 61 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 61 0 44 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 61 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 61 0 49 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 61 0 50 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 61 0 52 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 61 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 61 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 61 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 61 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 61 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 61 0 2 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 61 0 7 1 (by decide)),by decide,by decide⟩

def code4768 : List Nat := [0x6681fa07d, 0x6781fa07d, 0x6801fa07d, 0x6a81fa07d, 0x6b81fa07d, 0x6c01fa07d, 0x6d81fa07d, 0x6e01fa07d, 0x6f01fa07d, 0x7081fa07d, 0x7281fa07d, 0x7381fa07d, 0x7401fa07d, 0x7581fa07d, 0x7601fa07d, 0x7701fa07d, 0x7881fa07d, 0x7981fa07d, 0x7a01fa07d, 0x7b01fa07d, 0x7c81fa07d, 0x7d01fa07d, 0x7e81fa07d, 0x8001fa07d, 0x4181fe07f, 0x4201fe07f, 0x4481fe07f, 0x4681fe07f, 0x4781fe07f, 0x4801fe07f, 0x4a81fe07f, 0x4b81fe07f]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4768 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4768+i.val) = code4768[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4768 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4768+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4768 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 61 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 61 0 13 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 61 0 14 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 61 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 61 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 61 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 61 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 61 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 61 0 28 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 61 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 61 0 35 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 61 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 61 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 61 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 61 0 42 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 61 0 44 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 61 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 61 0 49 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 61 0 50 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 61 0 52 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 61 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 61 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 61 0 59 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 61 0 62 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 62 0 1 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 62 0 2 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 62 0 7 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 62 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 62 0 13 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 62 0 14 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 62 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 62 0 21 0 (by decide)),by decide,by decide⟩

def code4800 : List Nat := [0x4c01fe07f, 0x4d81fe07f, 0x4e01fe07f, 0x4f01fe07f, 0x5081fe07f, 0x5281fe07f, 0x5381fe07f, 0x5401fe07f, 0x5581fe07f, 0x5601fe07f, 0x5881fe07f, 0x5981fe07f, 0x5a01fe07f, 0x5b01fe07f, 0x5c81fe07f, 0x5d01fe07f, 0x5e81fe07f, 0x5f81fe07f, 0x6181fe07f, 0x6201fe07f, 0x6481fe07f, 0x6681fe07f, 0x6781fe07f, 0x6801fe07f, 0x6a81fe07f, 0x6b81fe07f, 0x6c01fe07f, 0x6d81fe07f, 0x6e01fe07f, 0x6f01fe07f, 0x7081fe07f, 0x7281fe07f]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4800 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4800+i.val) = code4800[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4800 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4800+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4800 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 62 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 62 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 62 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 62 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 62 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 62 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 62 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 62 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 62 0 41 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 62 0 42 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 62 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 62 0 49 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 62 0 50 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(endpointC h 62 0 52 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(endpointC h 62 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(endpointC h 62 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(endpointC h 62 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(endpointC h 62 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(endpointC h 62 0 1 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(endpointC h 62 0 2 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(endpointC h 62 0 7 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(endpointC h 62 0 11 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(endpointC h 62 0 13 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(endpointC h 62 0 14 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(endpointC h 62 0 19 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(endpointC h 62 0 21 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(endpointC h 62 0 22 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(endpointC h 62 0 25 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(endpointC h 62 0 26 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(endpointC h 62 0 28 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(endpointC h 62 0 31 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(endpointC h 62 0 35 1 (by decide)),by decide,by decide⟩

def code4832 : List Nat := [0x7381fe07f, 0x7401fe07f, 0x7581fe07f, 0x7601fe07f, 0x7701fe07f, 0x7881fe07f, 0x7981fe07f, 0x7a01fe07f, 0x7b01fe07f, 0x7c81fe07f, 0x7d01fe07f, 0x7e81fe07f, 0x7f81fe07f, 0xad410a005, 0x6f62b6, 0xadc10e007, 0x73e37c, 0x73e2b8, 0xe846f82b8, 0xae4112009, 0x7863a0, 0x7862ba, 0x78a3a2, 0xf147402ba, 0xf1c7442ba, 0xaec11600b, 0x7ce3c4, 0x7ce2bc, 0x7d23c6, 0xfa47882bc, 0xfac78c2bc, 0xfb47902bc]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4832 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4832+i.val) = code4832[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4832 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4832+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4832 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(endpointC h 62 0 37 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(endpointC h 62 0 38 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(endpointC h 62 0 41 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(endpointC h 62 0 42 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(endpointC h 62 0 44 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(endpointC h 62 0 47 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(endpointC h 62 0 49 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(endpointC h 62 0 50 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(endpointC h 62 0 52 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(endpointC h 62 0 55 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(endpointC h 62 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(endpointC h 62 0 59 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(endpointC h 62 0 61 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(missingC h 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(missingC h 2 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 2 1 (by decide) (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 2 2 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(missingC h 3 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 3 1 (by decide) (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 3 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 3 2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 3 2 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 3 3 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(missingC h 4 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 4 1 (by decide) (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 4 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 3 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 4 (by decide)),by decide,by decide⟩

def code4864 : List Nat := [0xaf411a00d, 0x8163e8, 0x81a3ea, 0x10347d02be, 0x81e3ec, 0x103c7d42be, 0x10447d82be, 0x104c7dc2be, 0xafc11e00f, 0x85e40c, 0x85e2c0, 0x86240e, 0x10c48182c0, 0x866410, 0x10cc81c2c0, 0x86a412, 0x10d48202c0, 0x86e414, 0x10dc8242c0, 0x10e48282c0, 0xb04122011, 0x8a6430, 0x8aa432, 0x11548602c2, 0x8ae434, 0x115c8642c2, 0x8b2436, 0x11648682c2, 0x8b6438, 0x116c86c2c2, 0x8ba43a, 0x11748702c2]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4864 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4864+i.val) = code4864[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4864 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4864+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4864 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(missingC h 5 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 1 (by decide) (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide) (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 4 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 5 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(missingC h 6 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 1 (by decide) (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 6 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 3 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 3 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 4 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 5 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 6 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(missingC h 7 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 1 (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 7 2 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide) (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 7 4 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 7 5 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 7 6 (by decide)),by decide,by decide⟩

def code4896 : List Nat := [0xb0c126013, 0x8f2456, 0x11e48a82c4, 0x8f6458, 0x11ec8ac2c4, 0x11f48b02c4, 0x11fc8b42c4, 0x12048b82c4, 0x120c8bc2c4, 0xb1412a015, 0x93a47a, 0x93e47c, 0x127c8f42c6, 0x94247e, 0x12848f82c6, 0x946480, 0x128c8fc2c6, 0x94a482, 0x12949002c6, 0x94e484, 0x129c9042c6, 0xb1c12e017, 0x98249e, 0x9864a0, 0x130c93c2c8, 0x98a4a2, 0x13149402c8, 0x98e4a4, 0x131c9442c8, 0x9924a6, 0x13249482c8, 0x9964a8]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4896 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4896+i.val) = code4896[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4896 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4896+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4896 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(missingC h 8 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 8 2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 2 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 8 3 (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 3 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 4 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 5 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 6 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 7 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(missingC h 9 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 3 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 9 3 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 9 5 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 9 6 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 9 7 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(missingC h 10 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 3 (by decide) (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 3 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 6 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 7 (by decide) (by decide)),by decide,by decide⟩

def code4928 : List Nat := [0x13349502c8, 0xb24132019, 0x9ca4c2, 0x9ce4c4, 0x139c9842ca, 0x9d24c6, 0x13a49882ca, 0x9d64c8, 0x13ac98c2ca, 0x9da4ca, 0x13b49902ca, 0x9de4cc, 0x9e24ce, 0xa124e6, 0xa164e8, 0xa1a4ea, 0xa1e4ec, 0xa224ee, 0xa264f0, 0xa2a4f2, 0xb3413a01d, 0xa5a50a, 0xa5e50c, 0x14bca142ce, 0xa6250e, 0x14c4a182ce, 0xa66510, 0x14cca1c2ce, 0xa6a512, 0x14d4a202ce, 0xa6e514, 0x14dca242ce]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4928 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4928+i.val) = code4928[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4928 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4928+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4928 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 8 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(missingC h 11 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 3 (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 11 3 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 11 6 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 3 (by decide) (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(missingC h 13 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 3 (by decide) (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 3 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 4 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 6 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 7 (by decide)),by decide,by decide⟩

def code4960 : List Nat := [0x14eca2c2ce, 0xb3c13e01f, 0xaa252e, 0xaa6530, 0x154ca5c2d0, 0xaaa532, 0x1554a602d0, 0xaae534, 0x155ca642d0, 0xab2536, 0x1564a682d0, 0xab6538, 0x156ca6c2d0, 0x1574a702d0, 0xabe53c, 0xb44142021, 0xaea552, 0xaee554, 0x15dcaa42d2, 0xaf2556, 0x15e4aa82d2, 0xaf6558, 0x15ecaac2d2, 0xafa55a, 0x15f4ab02d2, 0xafe55c, 0x15fcab42d2, 0xb0255e, 0xb06560, 0xb4c146023, 0x166caec2d4, 0x1674af02d4]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4960 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4960+i.val) = code4960[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4960 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4960+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4960 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 9 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(missingC h 14 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 3 (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 3 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 4 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 5 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 7 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 8 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(missingC h 15 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 3 (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 3 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 4 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 5 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 7 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(missingC h 16 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 3 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 4 (by decide)),by decide,by decide⟩

def code4992 : List Nat := [0xb3e57c, 0x167caf42d4, 0xb4257e, 0x1684af82d4, 0xb46580, 0x168cafc2d4, 0x1694b002d4, 0x169cb042d4, 0x16a4b082d4, 0xb5414a025, 0xb7e59c, 0xb8259e, 0x1704b382d6, 0xb865a0, 0x170cb3c2d6, 0xb8a5a2, 0x1714b402d6, 0xb8e5a4, 0x171cb442d6, 0xb925a6, 0x1724b482d6, 0xb965a8, 0x172cb4c2d6, 0xb9a5aa, 0x1734b502d6, 0xb5c14e027, 0xbc65c0, 0xbca5c2, 0xbce5c4, 0x179cb842d8, 0xbd25c6, 0x17a4b882d8]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4992 : ∀ i : Fin 32, (Classical.choose p1221Roots) (4992+i.val) = code4992[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4992 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (4992+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq4992 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 16 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 5 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 16 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 6 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 8 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 9 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 10 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(missingC h 17 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 3 (by decide) (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 4 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 6 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 7 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 9 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 10 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(missingC h 18 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 3 (by decide) (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 5 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 6 (by decide)),by decide,by decide⟩

def code5024 : List Nat := [0xbd65c8, 0x17acb8c2d8, 0xbda5ca, 0x17b4b902d8, 0xbde5cc, 0x17bcb942d8, 0xbe25ce, 0x17c4b982d8, 0x17ccb9c2d8, 0xb64152029, 0xc0e5e4, 0xc125e6, 0xc165e8, 0xc1a5ea, 0x1834bd02da, 0xc1e5ec, 0x183cbd42da, 0xc225ee, 0x1844bd82da, 0xc265f0, 0x184cbdc2da, 0xc2a5f2, 0x1854be02da, 0xc2e5f4, 0x185cbe42da, 0xb6c15602b, 0xc5a60a, 0x18b4c102dc, 0xc5e60c, 0x18bcc142dc, 0xc6260e, 0x18c4c182dc]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5024 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5024+i.val) = code5024[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5024 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5024+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5024 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 7 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 9 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 10 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 11 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(missingC h 19 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 3 (by decide) (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 19 6 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 19 7 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 19 9 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 19 10 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 19 11 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(missingC h 20 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 4 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 5 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 6 (by decide)),by decide,by decide⟩

def code5056 : List Nat := [0xc66610, 0x18ccc1c2dc, 0xc6a612, 0x18d4c202dc, 0xc6e614, 0x18dcc242dc, 0xc72616, 0x18e4c282dc, 0x18ecc2c2dc, 0x18f4c302dc, 0xca262e, 0xca6630, 0xcaa632, 0xcae634, 0xcb2636, 0xcb6638, 0xcba63a, 0xcbe63c, 0xcc263e, 0xb7c15e02f, 0xcea652, 0xcee654, 0xcf2656, 0xcf6658, 0x19eccac2e0, 0xcfa65a, 0x19f4cb02e0, 0xcfe65c, 0xd0265e, 0xd06660, 0xd0a662, 0xb84162031]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5056 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5056+i.val) = code5056[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5056 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5056+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5056 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 7 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 8 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 10 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 11 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 12 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(missingC h 22 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 22 7 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 22 8 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(missingC h 23 (by decide)),by decide,by decide⟩

def code5088 : List Nat := [0xd32676, 0xd36678, 0x1a6ccec2e2, 0xd3a67a, 0x1a74cf02e2, 0xd3e67c, 0x1a7ccf42e2, 0xd4267e, 0x1a84cf82e2, 0xd46680, 0x1a8ccfc2e2, 0xd4a682, 0x1a94d002e2, 0xd4e684, 0x1a9cd042e2, 0xd52686, 0x1aa4d082e2, 0x1aacd0c2e2, 0xb8c166033, 0xd7a69a, 0xd7e69c, 0xd8269e, 0x1b04d382e4, 0xd866a0, 0x1b0cd3c2e4, 0xd8a6a2, 0x1b14d402e4, 0xd8e6a4, 0x1b1cd442e4, 0xd926a6, 0x1b24d482e4, 0xd966a8]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5088 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5088+i.val) = code5088[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5088 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5088+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5088 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 5 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 6 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 7 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 8 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 10 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 11 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 12 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 13 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(missingC h 24 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 24 6 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 24 7 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 24 8 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 24 10 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 11 (by decide) (by decide)),by decide,by decide⟩

def code5120 : List Nat := [0x1b2cd4c2e4, 0xd9a6aa, 0x1b34d502e4, 0xd9e6ac, 0xb9416a035, 0xdc26be, 0xdc66c0, 0xdca6c2, 0x1b94d802e6, 0xdce6c4, 0xdd26c6, 0xdd66c8, 0x1bacd8c2e6, 0xdda6ca, 0xdde6cc, 0x1bbcd942e6, 0xde26ce, 0xde66d0, 0xb9c16e037, 0xe0a6e2, 0xe0e6e4, 0xe126e6, 0xe166e8, 0xe1a6ea, 0xe1e6ec, 0xe226ee, 0x1c44dd82e8, 0xe266f0, 0xe2a6f2, 0xe2e6f4, 0xba4172039, 0xe56708]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5120 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5120+i.val) = code5120[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5120 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5120+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5120 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 24 11 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 24 12 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(missingC h 25 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 25 6 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 25 11 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(missingC h 26 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 4 (by decide) (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 5 (by decide) (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 26 10 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(missingC h 27 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 5 (by decide) (by decide)),by decide,by decide⟩

def code5152 : List Nat := [0x1cace0c2ea, 0xe5a70a, 0x1cb4e102ea, 0xe5e70c, 0x1cbce142ea, 0xe6270e, 0x1cc4e182ea, 0xe66710, 0x1ccce1c2ea, 0xe6a712, 0x1cd4e202ea, 0xe6e714, 0x1cdce242ea, 0xe72716, 0x1ce4e282ea, 0xe76718, 0xbac17603b, 0xea272e, 0x1d44e582ec, 0xea6730, 0x1d4ce5c2ec, 0xeaa732, 0x1d54e602ec, 0xeae734, 0x1d5ce642ec, 0xeb2736, 0x1d64e682ec, 0xeb6738, 0x1d6ce6c2ec, 0xeba73a, 0x1d74e702ec, 0x1d7ce742ec]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5152 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5152+i.val) = code5152[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5152 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5152+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5152 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 27 5 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 27 6 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 27 7 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 27 8 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 27 10 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 27 11 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 27 12 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(missingC h 28 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 28 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 6 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 28 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 7 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 28 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 8 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 28 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 9 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 28 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 11 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 28 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 12 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 13 (by decide)),by decide,by decide⟩

def code5184 : List Nat := [0x1d84e782ec, 0xbb417a03d, 0xeea752, 0xeee754, 0x1ddcea42ee, 0xef2756, 0x1de4ea82ee, 0xef6758, 0x1deceac2ee, 0xefa75a, 0x1df4eb02ee, 0xefe75c, 0x1dfceb42ee, 0xf0275e, 0x1e04eb82ee, 0xf06760, 0x1e0cebc2ee, 0xf0a762, 0x1e14ec02ee, 0xbbc17e03f, 0xf36778, 0x1e6ceec2f0, 0xf3a77a, 0x1e74ef02f0, 0xf3e77c, 0x1e7cef42f0, 0xf4277e, 0x1e84ef82f0, 0xf46780, 0x1e8cefc2f0, 0xf4a782, 0x1e94f002f0]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5184 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5184+i.val) = code5184[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5184 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5184+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5184 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 14 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(missingC h 29 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 6 (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 7 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 8 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 9 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 10 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 12 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 13 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 14 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(missingC h 30 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 7 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 8 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 9 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 10 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 12 (by decide)),by decide,by decide⟩

def code5216 : List Nat := [0xf4e784, 0x1e9cf042f0, 0xf52786, 0xbc4182041, 0xf7e79c, 0xf8279e, 0x1f04f382f2, 0xf867a0, 0x1f0cf3c2f2, 0xf8a7a2, 0x1f14f402f2, 0xf8e7a4, 0x1f1cf442f2, 0xf927a6, 0x1f24f482f2, 0xf967a8, 0x1f2cf4c2f2, 0xf9a7aa, 0x1f34f502f2, 0xbcc186043, 0x1f94f802f4, 0xfce7c4, 0x1f9cf842f4, 0x1fa4f882f4, 0xfd67c8, 0x1facf8c2f4, 0x1fb4f902f4, 0x1fbcf942f4, 0x1fc4f982f4, 0x1fccf9c2f4, 0xbd418a045, 0x10127e6]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5216 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5216+i.val) = code5216[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5216 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5216+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5216 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 13 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(missingC h 31 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 7 (by decide) (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 8 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 9 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 10 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 12 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 13 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 14 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(missingC h 32 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 8 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 32 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 9 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 10 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 32 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 11 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 12 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 13 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 14 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 15 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(missingC h 33 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 8 (by decide) (by decide)),by decide,by decide⟩

def code5248 : List Nat := [0x10167e8, 0x202cfcc2f6, 0x101a7ea, 0x2034fd02f6, 0x101e7ec, 0x203cfd42f6, 0x10227ee, 0x2044fd82f6, 0x10267f0, 0x204cfdc2f6, 0x102a7f2, 0x2054fe02f6, 0x102e7f4, 0x205cfe42f6, 0xbdc18e047, 0x105a80a, 0x105e80c, 0x20bd0142f8, 0x106280e, 0x20c50182f8, 0x1066810, 0x20cd01c2f8, 0x106a812, 0x20d50202f8, 0x106e814, 0x20dd0242f8, 0x1072816, 0x20e50282f8, 0x1076818, 0x20ed02c2f8, 0x20f50302f8, 0xbe4192049]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5248 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5248+i.val) = code5248[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5248 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5248+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5248 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 9 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 10 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 11 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 12 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 13 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 14 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 15 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(missingC h 34 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 9 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 10 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 11 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 12 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 14 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 15 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 16 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(missingC h 35 (by decide)),by decide,by decide⟩

def code5280 : List Nat := [0x10a282e, 0x10a6830, 0x214d05c2fa, 0x10aa832, 0x21550602fa, 0x10ae834, 0x215d0642fa, 0x10b2836, 0x21650682fa, 0x10b6838, 0x216d06c2fa, 0x10ba83a, 0x21750702fa, 0x10be83c, 0x10c283e, 0xbec19604b, 0x10ea852, 0x10ee854, 0x21dd0a42fc, 0x10f2856, 0x21e50a82fc, 0x10f6858, 0x21ed0ac2fc, 0x10fa85a, 0x21f50b02fc, 0x10fe85c, 0x21fd0b42fc, 0x110285e, 0x22050b82fc, 0x1106860, 0x220d0bc2fc, 0x110a862]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5280 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5280+i.val) = code5280[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5280 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5280+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5280 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 35 9 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 35 10 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 35 11 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 35 12 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 35 14 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(missingC h 36 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 36 9 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 36 10 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 36 11 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 36 12 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 36 14 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 36 15 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 16 (by decide) (by decide)),by decide,by decide⟩

def code5312 : List Nat := [0x22150c02fc, 0xbf419a04d, 0x1132876, 0x1136878, 0x113a87a, 0x22750f02fe, 0x113e87c, 0x227d0f42fe, 0x114287e, 0x22850f82fe, 0x1146880, 0x228d0fc2fe, 0x114a882, 0x22951002fe, 0x114e884, 0x1152886, 0xbfc19e04f, 0x117a89a, 0x117e89c, 0x118289e, 0x11868a0, 0x118a8a2, 0x2315140300, 0x118e8a4, 0x11928a6, 0x11968a8, 0x119a8aa, 0xc041a2051, 0x11c28be, 0x11c68c0, 0x11ca8c2, 0x2395180302]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5312 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5312+i.val) = code5312[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5312 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5312+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5312 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 36 16 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(missingC h 37 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 37 10 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 37 11 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 37 12 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 37 13 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 37 14 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(missingC h 38 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 38 12 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(missingC h 39 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 39 10 (by decide)),by decide,by decide⟩

def code5344 : List Nat := [0x11ce8c4, 0x239d184302, 0x11d28c6, 0x23a5188302, 0x11d68c8, 0x23ad18c302, 0x11da8ca, 0x23b5190302, 0x11de8cc, 0x23bd194302, 0x11e28ce, 0x23c5198302, 0xc0c1a6053, 0x120a8e2, 0x120e8e4, 0x241d1c4304, 0x12128e6, 0x24251c8304, 0x12168e8, 0x242d1cc304, 0x121a8ea, 0x24351d0304, 0x121e8ec, 0x243d1d4304, 0x12228ee, 0x24451d8304, 0x12268f0, 0x244d1dc304, 0x122a8f2, 0x24551e0304, 0xc141aa055, 0x1252906]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5344 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5344+i.val) = code5344[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5344 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5344+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5344 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 39 11 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 39 12 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 39 14 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 39 15 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 39 16 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(missingC h 40 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 9 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 10 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 11 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 14 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 15 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 16 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(missingC h 41 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 8 (by decide) (by decide)),by decide,by decide⟩

def code5376 : List Nat := [0x1256908, 0x125a90a, 0x125e90c, 0x126290e, 0x24c5218306, 0x1266910, 0x24cd21c306, 0x126a912, 0x126e914, 0x1272916, 0x129a92a, 0x129e92c, 0x12a292e, 0x12a6930, 0x12aa932, 0x12ae934, 0x12b2936, 0x12b6938, 0x12ba93a, 0xc241b2059, 0x12e294e, 0x12e6950, 0x25cd29c30a, 0x12ea952, 0x25d52a030a, 0x12ee954, 0x25dd2a430a, 0x12f2956, 0x25e52a830a, 0x12f6958, 0x25ed2ac30a, 0x12fa95a]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5376 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5376+i.val) = code5376[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5376 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5376+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5376 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 41 12 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(missingC h 43 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 8 (by decide) (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 9 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 10 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 11 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 12 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 14 (by decide) (by decide)),by decide,by decide⟩

def code5408 : List Nat := [0x25f52b030a, 0x12fe95c, 0x25fd2b430a, 0x130295e, 0x26052b830a, 0x260d2bc30a, 0xc2c1b605b, 0x265d2e430c, 0x1332976, 0x26652e830c, 0x1336978, 0x266d2ec30c, 0x133a97a, 0x26752f030c, 0x133e97c, 0x267d2f430c, 0x134297e, 0x26852f830c, 0x1346980, 0x268d2fc30c, 0x134a982, 0x269530030c, 0x134e984, 0x269d30430c, 0xc341ba05d, 0x1376998, 0x137a99a, 0x137e99c, 0x26fd33430e, 0x138299e, 0x270533830e, 0x13869a0]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5408 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5408+i.val) = code5408[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5408 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5408+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5408 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 14 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 15 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 16 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 17 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(missingC h 44 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 9 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 10 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 11 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 12 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 13 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 15 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 16 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 17 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(missingC h 45 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 9 (by decide) (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 10 (by decide) (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 11 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 12 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 13 (by decide) (by decide)),by decide,by decide⟩

def code5440 : List Nat := [0x270d33c30e, 0x138a9a2, 0x271534030e, 0x138e9a4, 0x271d34430e, 0x13929a6, 0x272534830e, 0x13969a8, 0x272d34c30e, 0xc3c1be05f, 0x2785378310, 0x13c69c0, 0x278d37c310, 0x13ca9c2, 0x2795380310, 0x13ce9c4, 0x279d384310, 0x13d29c6, 0x27a5388310, 0x13d69c8, 0x27ad38c310, 0x13da9ca, 0x27b5390310, 0x13de9cc, 0x27bd394310, 0xc441c2061, 0x140e9e4, 0x281d3c4312, 0x14129e6, 0x14169e8, 0x282d3cc312, 0x141a9ea]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5440 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5440+i.val) = code5440[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5440 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5440+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5440 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 13 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 15 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 16 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 17 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(missingC h 46 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 10 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 11 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 12 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 13 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 15 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 16 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 17 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(missingC h 47 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 11 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 13 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide) (by decide)),by decide,by decide⟩

def code5472 : List Nat := [0x28353d0312, 0x141e9ec, 0x283d3d4312, 0x14229ee, 0x28453d8312, 0x14269f0, 0x284d3dc312, 0x1456a08, 0x145aa0a, 0x145ea0c, 0x1462a0e, 0x1466a10, 0x146aa12, 0x146ea14, 0xc541ca065, 0x149ea2c, 0x14a2a2e, 0x2945458316, 0x14a6a30, 0x294d45c316, 0x14aaa32, 0x2955460316, 0x14aea34, 0x295d464316, 0x14b2a36, 0x2965468316, 0x14b6a38, 0x296d46c316, 0x2975470316, 0xc5c1ce067, 0x14eaa52, 0x29d54a0318]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5472 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5472+i.val) = code5472[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5472 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5472+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5472 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 15 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 16 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 17 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(missingC h 49 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 11 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 12 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 13 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 15 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 16 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 17 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 18 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(missingC h 50 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 12 (by decide)),by decide,by decide⟩

def code5504 : List Nat := [0x14eea54, 0x29dd4a4318, 0x14f2a56, 0x29e54a8318, 0x14f6a58, 0x29ed4ac318, 0x14faa5a, 0x29f54b0318, 0x14fea5c, 0x29fd4b4318, 0x1502a5e, 0x2a054b8318, 0xc641d2069, 0x1532a76, 0x1536a78, 0x2a6d4ec31a, 0x153aa7a, 0x2a754f031a, 0x153ea7c, 0x2a7d4f431a, 0x1542a7e, 0x2a854f831a, 0x1546a80, 0x2a8d4fc31a, 0x154aa82, 0xc6c1d606b, 0x157ea9c, 0x2afd53431c, 0x1582a9e, 0x2b0553831c, 0x1586aa0, 0x2b0d53c31c]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5504 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5504+i.val) = code5504[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5504 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5504+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5504 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 13 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 16 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 17 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 18 (by decide) (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 18 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(missingC h 51 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 12 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 51 13 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 51 16 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 51 17 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 18 (by decide) (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(missingC h 52 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 52 13 (by decide) (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 13 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 52 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 14 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide)),by decide,by decide⟩

def code5536 : List Nat := [0x158aaa2, 0x2b1554031c, 0x158eaa4, 0x2b1d54431c, 0x1592aa6, 0x2b2554831c, 0xc741da06d, 0x15caac2, 0x2b9558031e, 0x15ceac4, 0x2b9d58431e, 0x15d2ac6, 0x2ba558831e, 0x15d6ac8, 0x2bad58c31e, 0x15daaca, 0x2bb559031e, 0xc7c1de06f, 0x1612ae6, 0x1616ae8, 0x2c2d5cc320, 0x161aaea, 0x2c355d0320, 0x161eaec, 0x2c3d5d4320, 0x1622aee, 0x2c455d8320, 0xc841e2071, 0x165ab0a, 0x165eb0c, 0x2cbd614322, 0x1662b0e]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5536 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5536+i.val) = code5536[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5536 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5536+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5536 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 52 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 17 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 52 18 (by decide) (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 18 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(missingC h 53 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 14 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 15 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 17 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 18 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 18 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(missingC h 54 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 15 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 18 (by decide) (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 18 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(missingC h 55 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 14 (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 55 15 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide)),by decide,by decide⟩

def code5568 : List Nat := [0x2cc5618322, 0x1666b10, 0x2ccd61c322, 0x166ab12, 0x2cd5620322, 0xc8c1e6073, 0x16a6b30, 0x2d4d65c324, 0x16aab32, 0x2d55660324, 0x16aeb34, 0x2d5d664324, 0x16b2b36, 0x2d65668324, 0xc941ea075, 0x16f2b56, 0x2de56a8326, 0x16f6b58, 0x2ded6ac326, 0x16fab5a, 0x2df56b0326, 0xc9c1ee077, 0x173ab7a, 0x173eb7c, 0x2e7d6f4328, 0x1742b7e, 0x2e856f8328, 0xca41f2079, 0x1782b9e, 0x1786ba0, 0x2f0d73c32a, 0x178aba2]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5568 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5568+i.val) = code5568[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5568 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5568+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5568 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 18 (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 55 18 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(missingC h 56 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 56 15 (by decide) (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 15 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 56 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 16 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide) (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(missingC h 57 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 57 16 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(missingC h 58 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(missingC h 59 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 16 (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 59 17 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide)),by decide,by decide⟩

def code5600 : List Nat := [0x2f1574032a, 0xcac1f607b, 0x17cebc4, 0x2f9d78432c, 0x17d2bc6, 0x2fa578832c, 0xcb41fa07d, 0x1816be8, 0x181abea, 0x30357d032e, 0xcbc1fe07f, 0x185ec0c, 0x1862c0e, 0x30c5818330, 0xcc4202081, 0x18aac32, 0x3155860332, 0xc56, 0x7f2bb95bca092, 0x1becde6, 0x1decee6, 0x1fecfe6, 0x1c4cde6, 0x1e4cee6, 0x204cfe6, 0x3899bec092, 0x3c99dec092, 0x4099fec092, 0x7f4bba5bd2096, 0x1bdcdea, 0x1ddceea, 0x1fdcfea]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5600 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5600+i.val) = code5600[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5600 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5600+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5600 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(missingC h 60 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 60 17 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(missingC h 61 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(missingC h 62 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 17 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(missingC h 63 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d))),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.chooseC (x:=72) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.adjacentC (x:=72) (y:=80) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.adjacentC (x:=72) (y:=80) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.adjacentC (x:=72) (y:=80) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.adjacentC (x:=72) (y:=104) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.adjacentC (x:=72) (y:=104) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.adjacentC (x:=72) (y:=104) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.differentC (x:=80) (y:=72) (z:=104) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.differentC (x:=80) (y:=72) (z:=104) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.differentC (x:=80) (y:=72) (z:=104) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.chooseC (x:=74) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.adjacentC (x:=74) (y:=76) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.adjacentC (x:=74) (y:=76) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.adjacentC (x:=74) (y:=76) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩

def code5632 : List Nat := [0x1c54dea, 0x1e54eea, 0x2054fea, 0x38a9bdc096, 0x3ca9ddc096, 0x40a9fdc096, 0x7f6bbb5bda09a, 0x1becdee, 0x1deceee, 0x1fecfee, 0x37d9bd409a, 0x3bd9dd409a, 0x3fd9fd409a, 0x7fabbd5bea0a2, 0x1c2cdf6, 0x1e2cef6, 0x202cff6, 0x37b9bcc0a2, 0x3bb9dcc0a2, 0x3fb9fcc0a2, 0x3859bdc0a2, 0x3c59ddc0a2, 0x4059fdc0a2, 0x80abc55c2a0c2, 0x1cace16, 0x1eacf16, 0x20ad016, 0x3959bec0c2, 0x3d59dec0c2, 0x4159fec0c2, 0x80cbc65c320c6, 0x1e44f1a]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5632 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5632+i.val) = code5632[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5632 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5632+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5632 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.adjacentC (x:=74) (y:=106) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.adjacentC (x:=74) (y:=106) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.adjacentC (x:=74) (y:=106) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.differentC (x:=76) (y:=74) (z:=106) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.differentC (x:=76) (y:=74) (z:=106) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.differentC (x:=76) (y:=74) (z:=106) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.chooseC (x:=76) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.adjacentC (x:=76) (y:=80) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.adjacentC (x:=76) (y:=80) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.adjacentC (x:=76) (y:=80) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.differentC (x:=74) (y:=76) (z:=80) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.differentC (x:=74) (y:=76) (z:=80) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.differentC (x:=74) (y:=76) (z:=80) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.chooseC (x:=80) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.adjacentC (x:=80) (y:=96) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.adjacentC (x:=80) (y:=96) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.adjacentC (x:=80) (y:=96) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.differentC (x:=76) (y:=80) (z:=72) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.differentC (x:=76) (y:=80) (z:=72) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.differentC (x:=76) (y:=80) (z:=72) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.differentC (x:=76) (y:=80) (z:=96) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.differentC (x:=76) (y:=80) (z:=96) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.differentC (x:=76) (y:=80) (z:=96) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.chooseC (x:=96) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.adjacentC (x:=96) (y:=128) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.adjacentC (x:=96) (y:=128) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.adjacentC (x:=96) (y:=128) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.differentC (x:=80) (y:=96) (z:=128) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.differentC (x:=80) (y:=96) (z:=128) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.differentC (x:=80) (y:=96) (z:=128) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.chooseC (x:=98) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.adjacentC (x:=98) (y:=102) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩

def code5664 : List Nat := [0x204501a, 0x205501a, 0x38a9c440c6, 0x3ca9e440c6, 0x810bc85c420ce, 0x1c4ce22, 0x1e4cf22, 0x204d022, 0x3899c340ce, 0x3c99e340ce, 0x409a0340ce, 0x812bc95c4a0d2, 0x3889bcc0d2, 0x3c89dcc0d2, 0x4089fcc0d2, 0x814bca5c520d6, 0x1e94f2a, 0x209502a, 0x3869bd40d6, 0x3c69dd40d6, 0x3d29dd40d6, 0x4129fd40d6, 0x824bd25c920f6, 0x3949c540f6, 0x3d49e540f6, 0x414a0540f6, 0x828bd45ca20fe, 0x1eacf52, 0x20ad052, 0x3959c940fe, 0x82abd55caa102, 0x3949c2c102]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5664 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5664+i.val) = code5664[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5664 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5664+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5664 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.adjacentC (x:=98) (y:=102) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.adjacentC (x:=98) (y:=106) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.differentC (x:=102) (y:=98) (z:=106) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.differentC (x:=102) (y:=98) (z:=106) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.chooseC (x:=102) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.adjacentC (x:=102) (y:=104) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.adjacentC (x:=102) (y:=104) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.adjacentC (x:=102) (y:=104) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.differentC (x:=104) (y:=102) (z:=98) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.differentC (x:=104) (y:=102) (z:=98) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.differentC (x:=104) (y:=102) (z:=98) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.chooseC (x:=104) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.differentC (x:=102) (y:=104) (z:=72) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.differentC (x:=102) (y:=104) (z:=72) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.differentC (x:=102) (y:=104) (z:=72) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.chooseC (x:=106) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.adjacentC (x:=106) (y:=122) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.adjacentC (x:=106) (y:=122) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.differentC (x:=98) (y:=106) (z:=74) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.differentC (x:=98) (y:=106) (z:=74) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.differentC (x:=122) (y:=106) (z:=74) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.differentC (x:=122) (y:=106) (z:=74) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.chooseC (x:=122) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.differentC (x:=126) (y:=122) (z:=106) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.differentC (x:=126) (y:=122) (z:=106) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.differentC (x:=126) (y:=122) (z:=106) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.chooseC (x:=126) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.adjacentC (x:=126) (y:=128) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.adjacentC (x:=126) (y:=128) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.differentC (x:=128) (y:=126) (z:=122) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.chooseC (x:=128) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.differentC (x:=126) (y:=128) (z:=96) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩

def code5696 : List Nat := [0x3d49e2c102, 0x414a02c102, 0x28cb365932c5960ca012, 0x20ed066, 0x24ed066, 0x26ed066, 0x22ed166, 0x26ed166, 0x28ed166, 0x24cd076, 0x24ed266, 0x28ed266, 0x26cd076, 0x26cd176, 0x26ed366, 0x28cd176, 0x28cd276, 0x28ed466, 0x214d066, 0x254d066, 0x274d066, 0x234d166, 0x274d166, 0x294d166, 0x24cd0a6, 0x254d266, 0x294d266, 0x26cd0a6, 0x26cd1a6, 0x274d366, 0x28cd1a6, 0x28cd2a6]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5696 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5696+i.val) = code5696[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5696 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5696+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5696 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.differentC (x:=126) (y:=128) (z:=96) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.differentC (x:=126) (y:=128) (z:=96) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.chooseC (x:=8) _ _ (labels (p:=p) (t:=t) (d:=d)).2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=16) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=16) (i:=0) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=16) (i:=0) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=16) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=16) (i:=1) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=16) (i:=1) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=16) (i:=2) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=16) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=16) (i:=2) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=16) (i:=3) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=16) (i:=3) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=16) (i:=3) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=16) (i:=4) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=16) (i:=4) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=16) (i:=4) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=40) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=40) (i:=0) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=40) (i:=0) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=40) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=40) (i:=1) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=40) (i:=1) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=40) (i:=2) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=40) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=40) (i:=2) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=40) (i:=3) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=40) (i:=3) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=40) (i:=3) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=40) (i:=4) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=40) (i:=4) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩

def code5728 : List Nat := [0x294d466, 0x429a0ec012, 0x469a2ec012, 0x4a9a4ec012, 0x529a8ec012, 0x28d3369934c5a60d2016, 0x20dd06a, 0x24dd06a, 0x26dd06a, 0x22dd16a, 0x26dd16a, 0x28dd16a, 0x24d506e, 0x24dd26a, 0x28dd26a, 0x26d506e, 0x26d516e, 0x26dd36a, 0x28d516e, 0x28d526e, 0x28dd46a, 0x215506a, 0x255506a, 0x275506a, 0x235516a, 0x275516a, 0x295516a, 0x24d50aa, 0x255526a, 0x295526a, 0x26d50aa, 0x26d51aa]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5728 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5728+i.val) = code5728[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5728 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5728+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5728 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.adjacentC (x:=8) (y:=40) (i:=4) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.differentC (x:=16) (y:=8) (z:=40) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.differentC (x:=16) (y:=8) (z:=40) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.differentC (x:=16) (y:=8) (z:=40) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.differentC (x:=16) (y:=8) (z:=40) (i:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.chooseC (x:=10) _ _ (labels (p:=p) (t:=t) (d:=d)).2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=12) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=12) (i:=0) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=12) (i:=0) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=12) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=12) (i:=1) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=12) (i:=1) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=12) (i:=2) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=12) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=12) (i:=2) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=12) (i:=3) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=12) (i:=3) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=12) (i:=3) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=12) (i:=4) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=12) (i:=4) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=12) (i:=4) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=42) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=42) (i:=0) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=42) (i:=0) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=42) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=42) (i:=1) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=42) (i:=1) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=42) (i:=2) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=42) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=42) (i:=2) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=42) (i:=3) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=42) (i:=3) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩

def code5760 : List Nat := [0x275536a, 0x28d51aa, 0x28d52aa, 0x295546a, 0x42aa0dc016, 0x46aa2dc016, 0x4aaa4dc016, 0x4eaa6dc016, 0x52aa8dc016, 0x28db36d936c5b60da01a, 0x20ed06e, 0x24ed06e, 0x26ed06e, 0x22ed16e, 0x26ed16e, 0x28ed16e, 0x24dd076, 0x24ed26e, 0x28ed26e, 0x26dd076, 0x26dd176, 0x26ed36e, 0x28dd176, 0x28dd276, 0x28ed46e, 0x41da0d401a, 0x45da2d401a, 0x49da4d401a, 0x4dda6d401a, 0x51da8d401a, 0x28eb37593ac5d60ea022, 0x212d076]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5760 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5760+i.val) = code5760[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5760 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5760+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5760 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=42) (i:=3) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=42) (i:=4) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=42) (i:=4) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.adjacentC (x:=10) (y:=42) (i:=4) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.differentC (x:=12) (y:=10) (z:=42) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.differentC (x:=12) (y:=10) (z:=42) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.differentC (x:=12) (y:=10) (z:=42) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.differentC (x:=12) (y:=10) (z:=42) (i:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.differentC (x:=12) (y:=10) (z:=42) (i:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.chooseC (x:=12) _ _ (labels (p:=p) (t:=t) (d:=d)).2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.adjacentC (x:=12) (y:=16) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.adjacentC (x:=12) (y:=16) (i:=0) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.adjacentC (x:=12) (y:=16) (i:=0) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.adjacentC (x:=12) (y:=16) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.adjacentC (x:=12) (y:=16) (i:=1) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.adjacentC (x:=12) (y:=16) (i:=1) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.adjacentC (x:=12) (y:=16) (i:=2) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.adjacentC (x:=12) (y:=16) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.adjacentC (x:=12) (y:=16) (i:=2) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.adjacentC (x:=12) (y:=16) (i:=3) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.adjacentC (x:=12) (y:=16) (i:=3) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.adjacentC (x:=12) (y:=16) (i:=3) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.adjacentC (x:=12) (y:=16) (i:=4) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.adjacentC (x:=12) (y:=16) (i:=4) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.adjacentC (x:=12) (y:=16) (i:=4) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.differentC (x:=10) (y:=12) (z:=16) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.differentC (x:=10) (y:=12) (z:=16) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.differentC (x:=10) (y:=12) (z:=16) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.differentC (x:=10) (y:=12) (z:=16) (i:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.differentC (x:=10) (y:=12) (z:=16) (i:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.chooseC (x:=16) _ _ (labels (p:=p) (t:=t) (d:=d)).2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.adjacentC (x:=16) (y:=32) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩

def code5792 : List Nat := [0x252d076, 0x272d076, 0x232d176, 0x272d176, 0x292d176, 0x24ed096, 0x252d276, 0x292d276, 0x26ed096, 0x26ed196, 0x272d376, 0x28ed196, 0x28ed296, 0x292d476, 0x41ba0cc022, 0x45ba2cc022, 0x49ba4cc022, 0x4dba6cc022, 0x51ba8cc022, 0x425a0dc022, 0x465a2dc022, 0x4a5a4dc022, 0x4e5a6dc022, 0x525a8dc022, 0x292b39594ac65612a042, 0x21ad096, 0x25ad096, 0x27ad096, 0x23ad196, 0x27ad196, 0x29ad196, 0x252d0d6]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5792 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5792+i.val) = code5792[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5792 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5792+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5792 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.adjacentC (x:=16) (y:=32) (i:=0) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.adjacentC (x:=16) (y:=32) (i:=0) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.adjacentC (x:=16) (y:=32) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.adjacentC (x:=16) (y:=32) (i:=1) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.adjacentC (x:=16) (y:=32) (i:=1) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.adjacentC (x:=16) (y:=32) (i:=2) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.adjacentC (x:=16) (y:=32) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.adjacentC (x:=16) (y:=32) (i:=2) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.adjacentC (x:=16) (y:=32) (i:=3) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.adjacentC (x:=16) (y:=32) (i:=3) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.adjacentC (x:=16) (y:=32) (i:=3) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.adjacentC (x:=16) (y:=32) (i:=4) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.adjacentC (x:=16) (y:=32) (i:=4) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.adjacentC (x:=16) (y:=32) (i:=4) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.differentC (x:=12) (y:=16) (z:=8) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.differentC (x:=12) (y:=16) (z:=8) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.differentC (x:=12) (y:=16) (z:=8) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.differentC (x:=12) (y:=16) (z:=8) (i:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.differentC (x:=12) (y:=16) (z:=8) (i:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.differentC (x:=12) (y:=16) (z:=32) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.differentC (x:=12) (y:=16) (z:=32) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.differentC (x:=12) (y:=16) (z:=32) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.differentC (x:=12) (y:=16) (z:=32) (i:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.differentC (x:=12) (y:=16) (z:=32) (i:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.chooseC (x:=32) _ _ (labels (p:=p) (t:=t) (d:=d)).2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.adjacentC (x:=32) (y:=64) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.adjacentC (x:=32) (y:=64) (i:=0) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.adjacentC (x:=32) (y:=64) (i:=0) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.adjacentC (x:=32) (y:=64) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.adjacentC (x:=32) (y:=64) (i:=1) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.adjacentC (x:=32) (y:=64) (i:=1) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.adjacentC (x:=32) (y:=64) (i:=2) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩

def code5824 : List Nat := [0x25ad296, 0x29ad296, 0x272d0d6, 0x272d1d6, 0x27ad396, 0x292d1d6, 0x292d2d6, 0x29ad496, 0x435a0ec042, 0x475a2ec042, 0x4b5a4ec042, 0x4f5a6ec042, 0x535a8ec042, 0x293339994cc666132046, 0x214509a, 0x254509a, 0x274509a, 0x234519a, 0x274519a, 0x294519a, 0x25350a2, 0x254529a, 0x294529a, 0x27350a2, 0x27351a2, 0x274539a, 0x29351a2, 0x29352a2, 0x294549a, 0x215509a, 0x255509a, 0x275509a]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5824 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5824+i.val) = code5824[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5824 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5824+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5824 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.adjacentC (x:=32) (y:=64) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.adjacentC (x:=32) (y:=64) (i:=2) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.adjacentC (x:=32) (y:=64) (i:=3) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.adjacentC (x:=32) (y:=64) (i:=3) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.adjacentC (x:=32) (y:=64) (i:=3) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.adjacentC (x:=32) (y:=64) (i:=4) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.adjacentC (x:=32) (y:=64) (i:=4) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.adjacentC (x:=32) (y:=64) (i:=4) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.differentC (x:=16) (y:=32) (z:=64) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.differentC (x:=16) (y:=32) (z:=64) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.differentC (x:=16) (y:=32) (z:=64) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.differentC (x:=16) (y:=32) (z:=64) (i:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.differentC (x:=16) (y:=32) (z:=64) (i:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.chooseC (x:=34) _ _ (labels (p:=p) (t:=t) (d:=d)).2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=38) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=38) (i:=0) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=38) (i:=0) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=38) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=38) (i:=1) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=38) (i:=1) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=38) (i:=2) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=38) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=38) (i:=2) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=38) (i:=3) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=38) (i:=3) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=38) (i:=3) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=38) (i:=4) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=38) (i:=4) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=38) (i:=4) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=42) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=42) (i:=0) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=42) (i:=0) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩

def code5856 : List Nat := [0x235519a, 0x275519a, 0x295519a, 0x25350aa, 0x255529a, 0x295529a, 0x27350aa, 0x27351aa, 0x275539a, 0x29351aa, 0x29352aa, 0x295549a, 0x42aa144046, 0x46aa344046, 0x4aaa544046, 0x4eaa744046, 0x52aa944046, 0x29433a1950c68614204e, 0x214d0a2, 0x254d0a2, 0x274d0a2, 0x234d1a2, 0x274d1a2, 0x294d1a2, 0x25450a6, 0x254d2a2, 0x294d2a2, 0x27450a6, 0x27451a6, 0x274d3a2, 0x29451a6, 0x29452a6]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5856 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5856+i.val) = code5856[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5856 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5856+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5856 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=42) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=42) (i:=1) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=42) (i:=1) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=42) (i:=2) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=42) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=42) (i:=2) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=42) (i:=3) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=42) (i:=3) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=42) (i:=3) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=42) (i:=4) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=42) (i:=4) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.adjacentC (x:=34) (y:=42) (i:=4) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.differentC (x:=38) (y:=34) (z:=42) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.differentC (x:=38) (y:=34) (z:=42) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.differentC (x:=38) (y:=34) (z:=42) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.differentC (x:=38) (y:=34) (z:=42) (i:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.differentC (x:=38) (y:=34) (z:=42) (i:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.chooseC (x:=38) _ _ (labels (p:=p) (t:=t) (d:=d)).2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.adjacentC (x:=38) (y:=40) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.adjacentC (x:=38) (y:=40) (i:=0) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.adjacentC (x:=38) (y:=40) (i:=0) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.adjacentC (x:=38) (y:=40) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.adjacentC (x:=38) (y:=40) (i:=1) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.adjacentC (x:=38) (y:=40) (i:=1) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.adjacentC (x:=38) (y:=40) (i:=2) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.adjacentC (x:=38) (y:=40) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.adjacentC (x:=38) (y:=40) (i:=2) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.adjacentC (x:=38) (y:=40) (i:=3) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.adjacentC (x:=38) (y:=40) (i:=3) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.adjacentC (x:=38) (y:=40) (i:=3) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.adjacentC (x:=38) (y:=40) (i:=4) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.adjacentC (x:=38) (y:=40) (i:=4) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩

def code5888 : List Nat := [0x294d4a2, 0x429a13404e, 0x469a33404e, 0x4a9a53404e, 0x4e9a73404e, 0x529a93404e, 0x294b3a5952c69614a052, 0x428a0cc052, 0x468a2cc052, 0x4a8a4cc052, 0x4e8a6cc052, 0x528a8cc052, 0x29533a9954c6a6152056, 0x21950aa, 0x25950aa, 0x27950aa, 0x23951aa, 0x27951aa, 0x29951aa, 0x25550ca, 0x25952aa, 0x29952aa, 0x27550ca, 0x27551ca, 0x27953aa, 0x29551ca, 0x29552ca, 0x29954aa, 0x426a0d4056, 0x466a2d4056, 0x4a6a4d4056, 0x4e6a6d4056]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5888 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5888+i.val) = code5888[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5888 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5888+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5888 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.adjacentC (x:=38) (y:=40) (i:=4) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.differentC (x:=40) (y:=38) (z:=34) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.differentC (x:=40) (y:=38) (z:=34) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.differentC (x:=40) (y:=38) (z:=34) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.differentC (x:=40) (y:=38) (z:=34) (i:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.differentC (x:=40) (y:=38) (z:=34) (i:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.chooseC (x:=40) _ _ (labels (p:=p) (t:=t) (d:=d)).2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.differentC (x:=38) (y:=40) (z:=8) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.differentC (x:=38) (y:=40) (z:=8) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.differentC (x:=38) (y:=40) (z:=8) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.differentC (x:=38) (y:=40) (z:=8) (i:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.differentC (x:=38) (y:=40) (z:=8) (i:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.chooseC (x:=42) _ _ (labels (p:=p) (t:=t) (d:=d)).2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.adjacentC (x:=42) (y:=58) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.adjacentC (x:=42) (y:=58) (i:=0) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.adjacentC (x:=42) (y:=58) (i:=0) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.adjacentC (x:=42) (y:=58) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.adjacentC (x:=42) (y:=58) (i:=1) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.adjacentC (x:=42) (y:=58) (i:=1) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.adjacentC (x:=42) (y:=58) (i:=2) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.adjacentC (x:=42) (y:=58) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.adjacentC (x:=42) (y:=58) (i:=2) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.adjacentC (x:=42) (y:=58) (i:=3) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.adjacentC (x:=42) (y:=58) (i:=3) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.adjacentC (x:=42) (y:=58) (i:=3) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.adjacentC (x:=42) (y:=58) (i:=4) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.adjacentC (x:=42) (y:=58) (i:=4) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.adjacentC (x:=42) (y:=58) (i:=4) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.differentC (x:=34) (y:=42) (z:=10) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.differentC (x:=34) (y:=42) (z:=10) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.differentC (x:=34) (y:=42) (z:=10) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.differentC (x:=34) (y:=42) (z:=10) (i:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩

def code5920 : List Nat := [0x526a8d4056, 0x432a0d4056, 0x472a2d4056, 0x4b2a4d4056, 0x4f2a6d4056, 0x532a8d4056, 0x29933c9964c726192076, 0x21a50ca, 0x25a50ca, 0x27a50ca, 0x27a51ca, 0x29a51ca, 0x25950d2, 0x25a52ca, 0x29a52ca, 0x27950d2, 0x27951d2, 0x27a53ca, 0x29951d2, 0x29952d2, 0x434a154076, 0x474a354076, 0x4b4a554076, 0x534a954076, 0x29a33d1968c7461a207e, 0x21ad0d2, 0x25ad0d2, 0x27ad0d2, 0x27ad1d2, 0x29ad1d2, 0x25a50d6, 0x29ad2d2]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5920 : ∀ i : Fin 32, (Classical.choose p1221Roots) (5920+i.val) = code5920[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5920 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5920+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5920 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.Glued.differentC (x:=34) (y:=42) (z:=10) (i:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.differentC (x:=58) (y:=42) (z:=10) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.differentC (x:=58) (y:=42) (z:=10) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.differentC (x:=58) (y:=42) (z:=10) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.differentC (x:=58) (y:=42) (z:=10) (i:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.differentC (x:=58) (y:=42) (z:=10) (i:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.chooseC (x:=58) _ _ (labels (p:=p) (t:=t) (d:=d)).2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.adjacentC (x:=58) (y:=62) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.adjacentC (x:=58) (y:=62) (i:=0) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.adjacentC (x:=58) (y:=62) (i:=0) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.Glued.adjacentC (x:=58) (y:=62) (i:=1) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.Glued.adjacentC (x:=58) (y:=62) (i:=1) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.Glued.adjacentC (x:=58) (y:=62) (i:=2) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.Glued.adjacentC (x:=58) (y:=62) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.Glued.adjacentC (x:=58) (y:=62) (i:=2) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.Glued.adjacentC (x:=58) (y:=62) (i:=3) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.Glued.adjacentC (x:=58) (y:=62) (i:=3) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.Glued.adjacentC (x:=58) (y:=62) (i:=3) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.Glued.adjacentC (x:=58) (y:=62) (i:=4) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.Glued.adjacentC (x:=58) (y:=62) (i:=4) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.Glued.differentC (x:=62) (y:=58) (z:=42) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.Glued.differentC (x:=62) (y:=58) (z:=42) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.Glued.differentC (x:=62) (y:=58) (z:=42) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.Glued.differentC (x:=62) (y:=58) (z:=42) (i:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.Glued.chooseC (x:=62) _ _ (labels (p:=p) (t:=t) (d:=d)).2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.Glued.adjacentC (x:=62) (y:=64) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.Glued.adjacentC (x:=62) (y:=64) (i:=0) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.Glued.adjacentC (x:=62) (y:=64) (i:=0) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.Glued.adjacentC (x:=62) (y:=64) (i:=1) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.Glued.adjacentC (x:=62) (y:=64) (i:=1) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.Glued.adjacentC (x:=62) (y:=64) (i:=2) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.Glued.adjacentC (x:=62) (y:=64) (i:=2) (j:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩

def code5952 : List Nat := [0x27a50d6, 0x27a51d6, 0x27ad3d2, 0x29a51d6, 0x29a52d6, 0x4b5a59407e, 0x29ab3d596ac7561aa082, 0x474a32c082, 0x4b4a52c082, 0x534a92c082]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5952 : ∀ i : Fin 10, (Classical.choose p1221Roots) (5952+i.val) = code5952[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p1221Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5952 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (i : Fin 10) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) (5952+i.val))
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq5952 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9
  · rw [h0]
    exact ⟨(Wedge.Glued.adjacentC (x:=62) (y:=64) (i:=3) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.Glued.adjacentC (x:=62) (y:=64) (i:=3) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.Glued.adjacentC (x:=62) (y:=64) (i:=3) (j:=3) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.Glued.adjacentC (x:=62) (y:=64) (i:=4) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.Glued.adjacentC (x:=62) (y:=64) (i:=4) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.Glued.differentC (x:=64) (y:=62) (z:=58) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.Glued.chooseC (x:=64) _ _ (labels (p:=p) (t:=t) (d:=d)).2 (by decide) (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.Glued.differentC (x:=62) (y:=64) (z:=32) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.Glued.differentC (x:=62) (y:=64) (z:=32) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.Glued.differentC (x:=62) (y:=64) (z:=32) (i:=4) _ _ (labels (p:=p) (t:=t) (d:=d)).2 h.ord (by decide) (by decide) (by decide)),by decide,by decide⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem range {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,21] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,21] [7,11,22,24,25,26,41,42,60] d) (j : Nat) (hl : 4512 ≤ j) (hh : j<5962) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose p1221Roots) j)
  Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  by_cases e0_23 : j < 5248
  · by_cases e0_11 : j < 4864
    · by_cases e0_5 : j < 4672
      · by_cases e0_2 : j < 4576
        · by_cases e0_1 : j < 4544
          · have v := valid4512 h sub fit ⟨j-4512,by omega⟩
            rw [show 4512+(j-4512)=j by omega] at v
            exact v
          · have v := valid4544 h sub fit ⟨j-4544,by omega⟩
            rw [show 4544+(j-4544)=j by omega] at v
            exact v
        · by_cases e2_3 : j < 4608
          · have v := valid4576 h sub fit ⟨j-4576,by omega⟩
            rw [show 4576+(j-4576)=j by omega] at v
            exact v
          · by_cases e3_4 : j < 4640
            · have v := valid4608 h sub fit ⟨j-4608,by omega⟩
              rw [show 4608+(j-4608)=j by omega] at v
              exact v
            · have v := valid4640 h sub fit ⟨j-4640,by omega⟩
              rw [show 4640+(j-4640)=j by omega] at v
              exact v
      · by_cases e5_8 : j < 4768
        · by_cases e5_6 : j < 4704
          · have v := valid4672 h sub fit ⟨j-4672,by omega⟩
            rw [show 4672+(j-4672)=j by omega] at v
            exact v
          · by_cases e6_7 : j < 4736
            · have v := valid4704 h sub fit ⟨j-4704,by omega⟩
              rw [show 4704+(j-4704)=j by omega] at v
              exact v
            · have v := valid4736 h sub fit ⟨j-4736,by omega⟩
              rw [show 4736+(j-4736)=j by omega] at v
              exact v
        · by_cases e8_9 : j < 4800
          · have v := valid4768 h sub fit ⟨j-4768,by omega⟩
            rw [show 4768+(j-4768)=j by omega] at v
            exact v
          · by_cases e9_10 : j < 4832
            · have v := valid4800 h sub fit ⟨j-4800,by omega⟩
              rw [show 4800+(j-4800)=j by omega] at v
              exact v
            · have v := valid4832 h sub fit ⟨j-4832,by omega⟩
              rw [show 4832+(j-4832)=j by omega] at v
              exact v
    · by_cases e11_17 : j < 5056
      · by_cases e11_14 : j < 4960
        · by_cases e11_12 : j < 4896
          · have v := valid4864 h sub fit ⟨j-4864,by omega⟩
            rw [show 4864+(j-4864)=j by omega] at v
            exact v
          · by_cases e12_13 : j < 4928
            · have v := valid4896 h sub fit ⟨j-4896,by omega⟩
              rw [show 4896+(j-4896)=j by omega] at v
              exact v
            · have v := valid4928 h sub fit ⟨j-4928,by omega⟩
              rw [show 4928+(j-4928)=j by omega] at v
              exact v
        · by_cases e14_15 : j < 4992
          · have v := valid4960 h sub fit ⟨j-4960,by omega⟩
            rw [show 4960+(j-4960)=j by omega] at v
            exact v
          · by_cases e15_16 : j < 5024
            · have v := valid4992 h sub fit ⟨j-4992,by omega⟩
              rw [show 4992+(j-4992)=j by omega] at v
              exact v
            · have v := valid5024 h sub fit ⟨j-5024,by omega⟩
              rw [show 5024+(j-5024)=j by omega] at v
              exact v
      · by_cases e17_20 : j < 5152
        · by_cases e17_18 : j < 5088
          · have v := valid5056 h sub fit ⟨j-5056,by omega⟩
            rw [show 5056+(j-5056)=j by omega] at v
            exact v
          · by_cases e18_19 : j < 5120
            · have v := valid5088 h sub fit ⟨j-5088,by omega⟩
              rw [show 5088+(j-5088)=j by omega] at v
              exact v
            · have v := valid5120 h sub fit ⟨j-5120,by omega⟩
              rw [show 5120+(j-5120)=j by omega] at v
              exact v
        · by_cases e20_21 : j < 5184
          · have v := valid5152 h sub fit ⟨j-5152,by omega⟩
            rw [show 5152+(j-5152)=j by omega] at v
            exact v
          · by_cases e21_22 : j < 5216
            · have v := valid5184 h sub fit ⟨j-5184,by omega⟩
              rw [show 5184+(j-5184)=j by omega] at v
              exact v
            · have v := valid5216 h sub fit ⟨j-5216,by omega⟩
              rw [show 5216+(j-5216)=j by omega] at v
              exact v
  · by_cases e23_34 : j < 5600
    · by_cases e23_28 : j < 5408
      · by_cases e23_25 : j < 5312
        · by_cases e23_24 : j < 5280
          · have v := valid5248 h sub fit ⟨j-5248,by omega⟩
            rw [show 5248+(j-5248)=j by omega] at v
            exact v
          · have v := valid5280 h sub fit ⟨j-5280,by omega⟩
            rw [show 5280+(j-5280)=j by omega] at v
            exact v
        · by_cases e25_26 : j < 5344
          · have v := valid5312 h sub fit ⟨j-5312,by omega⟩
            rw [show 5312+(j-5312)=j by omega] at v
            exact v
          · by_cases e26_27 : j < 5376
            · have v := valid5344 h sub fit ⟨j-5344,by omega⟩
              rw [show 5344+(j-5344)=j by omega] at v
              exact v
            · have v := valid5376 h sub fit ⟨j-5376,by omega⟩
              rw [show 5376+(j-5376)=j by omega] at v
              exact v
      · by_cases e28_31 : j < 5504
        · by_cases e28_29 : j < 5440
          · have v := valid5408 h sub fit ⟨j-5408,by omega⟩
            rw [show 5408+(j-5408)=j by omega] at v
            exact v
          · by_cases e29_30 : j < 5472
            · have v := valid5440 h sub fit ⟨j-5440,by omega⟩
              rw [show 5440+(j-5440)=j by omega] at v
              exact v
            · have v := valid5472 h sub fit ⟨j-5472,by omega⟩
              rw [show 5472+(j-5472)=j by omega] at v
              exact v
        · by_cases e31_32 : j < 5536
          · have v := valid5504 h sub fit ⟨j-5504,by omega⟩
            rw [show 5504+(j-5504)=j by omega] at v
            exact v
          · by_cases e32_33 : j < 5568
            · have v := valid5536 h sub fit ⟨j-5536,by omega⟩
              rw [show 5536+(j-5536)=j by omega] at v
              exact v
            · have v := valid5568 h sub fit ⟨j-5568,by omega⟩
              rw [show 5568+(j-5568)=j by omega] at v
              exact v
    · by_cases e34_40 : j < 5792
      · by_cases e34_37 : j < 5696
        · by_cases e34_35 : j < 5632
          · have v := valid5600 h sub fit ⟨j-5600,by omega⟩
            rw [show 5600+(j-5600)=j by omega] at v
            exact v
          · by_cases e35_36 : j < 5664
            · have v := valid5632 h sub fit ⟨j-5632,by omega⟩
              rw [show 5632+(j-5632)=j by omega] at v
              exact v
            · have v := valid5664 h sub fit ⟨j-5664,by omega⟩
              rw [show 5664+(j-5664)=j by omega] at v
              exact v
        · by_cases e37_38 : j < 5728
          · have v := valid5696 h sub fit ⟨j-5696,by omega⟩
            rw [show 5696+(j-5696)=j by omega] at v
            exact v
          · by_cases e38_39 : j < 5760
            · have v := valid5728 h sub fit ⟨j-5728,by omega⟩
              rw [show 5728+(j-5728)=j by omega] at v
              exact v
            · have v := valid5760 h sub fit ⟨j-5760,by omega⟩
              rw [show 5760+(j-5760)=j by omega] at v
              exact v
      · by_cases e40_43 : j < 5888
        · by_cases e40_41 : j < 5824
          · have v := valid5792 h sub fit ⟨j-5792,by omega⟩
            rw [show 5792+(j-5792)=j by omega] at v
            exact v
          · by_cases e41_42 : j < 5856
            · have v := valid5824 h sub fit ⟨j-5824,by omega⟩
              rw [show 5824+(j-5824)=j by omega] at v
              exact v
            · have v := valid5856 h sub fit ⟨j-5856,by omega⟩
              rw [show 5856+(j-5856)=j by omega] at v
              exact v
        · by_cases e43_44 : j < 5920
          · have v := valid5888 h sub fit ⟨j-5888,by omega⟩
            rw [show 5888+(j-5888)=j by omega] at v
            exact v
          · by_cases e44_45 : j < 5952
            · have v := valid5920 h sub fit ⟨j-5920,by omega⟩
              rw [show 5920+(j-5920)=j by omega] at v
              exact v
            · have v := valid5952 h sub fit ⟨j-5952,by omega⟩
              rw [show 5952+(j-5952)=j by omega] at v
              exact v

end P1221CollectivePhysical

open Wedge Q7.FiveReach CertFive
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R2_H2_R1.H4 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R2_H2_R1.H4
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

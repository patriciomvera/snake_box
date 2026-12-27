import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72022507954179) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4342021) (leaf 4374789))) (.fork (leaf 21441483431939) (.fork (leaf 648721082183211673325238550535) (leaf 4210951)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 42334217707533))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 44535522664463) (.fork (leaf 4260111) (leaf 44531361898505))) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448230117843501064))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4342033) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801122309))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30238247673863) (.fork (leaf 48930482233365) (leaf 698225385127853240133640929290))) (.fork (leaf 4292891) (.fork (leaf 18143888236565) (leaf 51129505521691)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 18144022454287) (leaf 18144022437905))) (.fork (leaf 18143888220177) (.fork (leaf 713101823203226734181224775704) (leaf 4260129))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342049) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339772715047) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872))) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4358441) (leaf 58827026571307))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))) (.fork (.fork (leaf 95111044505613) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 25841409253391))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 747749031476021552104815771662) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (leaf 4358447) (.fork (leaf 26941189365801) (leaf 26941189365777))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26941055115281) (.fork (leaf 762625470141591779518863147028) (leaf 31339772813353))) (.fork (leaf 31339772715033) (.fork (leaf 31339638497305) (leaf 69823216672815)))) (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 46734412161093) (leaf 55530505183301))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 42336097181701) (.fork (leaf 46734143692805) (leaf 46734412128261))) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 44535388905541) (leaf 48933972287557)))) (.fork (.fork (leaf 51132995575877) (.fork (leaf 4391237) (leaf 47834058006599))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (.fork (leaf 4292939) (leaf 822053845287203943693542785036))) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))) (.fork (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))) (.fork (leaf 4342093) (.fork (leaf 4391245) (leaf 43435743043599))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849414) (leaf 4211023))) (.fork (leaf 44535523156041) (.fork (leaf 44535523155985) (leaf 44535523123217)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 44535388905489) (leaf 53331750395921))) (.fork (leaf 63227757764691) (.fork (leaf 51133264076821) (leaf 841863304062557166928214507588))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106603593) (.fork (leaf 53332287348809) (leaf 48934106505241))) (.fork (leaf 53332287332425) (.fork (leaf 48933972287513) (leaf 51133398212635)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 861672762837928402911926845468) (leaf 4342109))) (.fork (leaf 69825364418639) (.fork (leaf 4366867) (leaf 124801348558915))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 57731273269289))) (.fork (leaf 57731139051561) (.fork (leaf 59930564993069) (leaf 59930162339885))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826438094895) (.fork (leaf 64329148440629) (leaf 69826975031351))) (.fork (leaf 4301323) (.fork (leaf 69827243696219) (leaf 69827243696187)))) (.fork (.fork (leaf 137997233119347) (.fork (leaf 69827243630683) (leaf 69827243630651))) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 945862961526514563876414799934) (leaf 4235779))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4571523) (leaf 81922811273347))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 78624276406403))) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 84122371432583)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 85221614641283))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 980510172086854270676569718796)))) (.fork (.fork (leaf 4440461) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414901474535384244131266576) (leaf 4506001))) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 4473237)))) (.fork (.fork (leaf 4522389) (.fork (leaf 100615985504407) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 101717107744919))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119309428007049) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)))) (.fork (.fork (leaf 106115288539289) (.fork (leaf 4473241) (leaf 4538777))) (.fork (leaf 4571545) (.fork (leaf 87421577420827) (leaf 1015176725534081272640691126410))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 92, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 106113677910169) (.fork (leaf 123705863954585) (leaf 123705863954577))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 123708011454621))) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806583574659) (.fork (leaf 99517413499013) (leaf 125905692565637))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 105015642808487) (leaf 4506023))) (.fork (leaf 129204361732267) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 130303739125805) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 103915459813421))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (leaf 4440493) (.fork (leaf 4506029) (leaf 131403384971407)))) (.fork (.fork (leaf 131404458745999) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 132503030833297) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756))) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 136905640845493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 135801968418967))) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830362490931464203714614) (leaf 106115691389111)))) (.fork (.fork (leaf 136905775063223) (.fork (leaf 4407735) (leaf 136901614297269))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 136901614297241))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136901614280857))) (.fork (leaf 136902151184537) (.fork (leaf 138001528610971) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139100905971885) (.fork (leaf 106115691405495) (leaf 106115691405487))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167))) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))) (.fork (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 125907571875973) (leaf 113812943986823))) (.fork (leaf 127007083520135) (.fork (leaf 114912858284231) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441495734758279361364040))) (.fork (leaf 132506789224649) (.fork (leaf 4506057) (leaf 1134023806189555049689116655690)))) (.fork (.fork (leaf 4506059) (.fork (leaf 131406606491847) (leaf 131406606491791))) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 123710025113807) (leaf 132507191877839))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506063) (.fork (leaf 132505178595529) (leaf 132506252353743))) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353737)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 123709890961621))) (.fork (leaf 135804653068439) (.fork (leaf 123709622509781) (leaf 136903762043093))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 136903761928345) (.fork (leaf 122610379350171) (leaf 139103322218715))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (.fork (leaf 1178595087880760525202285363292) (leaf 141304224555229)))) (.fork (.fork (leaf 4489693) (.fork (leaf 4587997) (leaf 123710025195735))) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4538847)))) (.fork (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424161) (.fork (leaf 4489697) (leaf 4538849))) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805726941411) (.fork (leaf 135805190037671) (leaf 136905372803303))) (.fork (leaf 132506789404873) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 1208304440340565946931072008296) (leaf 141303956250857))) (.fork (leaf 4506089) (.fork (leaf 138004750229731) (leaf 138004481728683))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507192090831) (leaf 132507192090799)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423))) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4407791) (leaf 4456943))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507192074449) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4506097) (leaf 4530727))) (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005287166179))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138005018599603) (.fork (leaf 139104933028083) (leaf 136905641320661))) (.fork (leaf 136905641320629) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 141304224751861))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606)))) (.fork (.fork (leaf 4456951) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177874552))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 139105067229371))) (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105066770555) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4555261) (leaf 4432411))) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224751809))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745)))) (.fork (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927))) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1318945))) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (leaf 1400875) (.fork (leaf 1515577) (leaf 1548349))) (.fork (leaf 1564735) (.fork (leaf 1597507) (leaf 1613893))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (leaf 1712209) (.fork (leaf 1777753) (leaf 1794139))) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2105473) (.fork (leaf 96216998600721) (leaf 137998441078801))) (.fork (leaf 137998977949721) (.fork (leaf 9663807499) (leaf 9664815120))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 56 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 12885426187) (leaf 12886040640))) (.fork (leaf 548875) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672))) (.fork (leaf 105562780467216) (.fork (leaf 136349106503696) (leaf 138548129792016))))) :=
  ⟨⟨⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩,⟨(jointC h 4 0 32 0 (by decide)),⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 61 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩,⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12886106176) (.fork (leaf 13422977096) (leaf 16644202616))) (.fork (leaf 16912638076) (.fork (leaf 11678277678) (leaf 12080930868)))) (.fork (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 548899))) (.fork (leaf 1335363) (.fork (leaf 16643981347) (leaf 16644333688))))) :=
  ⟨⟨⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩,⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 32 0 (by decide))⟩⟩,⟨(jointC h 16 1 32 0 (by decide)),⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 116559910174766)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 105565196386356))) (.fork (leaf 12080144436) (.fork (leaf 136351522422836) (leaf 138550545711156))))) :=
  ⟨⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩,⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 136351656640566))) (.fork (leaf 138550679928886) (.fork (leaf 12885450816) (leaf 13087801408)))) (.fork (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (leaf 117660629778496) (.fork (leaf 136352327729216) (leaf 138551351017536))))) :=
  ⟨⟨⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩,⟨(jointC h 26 0 61 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13825065027) (leaf 14228676692))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 16912449603) (leaf 16913031292))) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 136353267253326))))) :=
  ⟨⟨⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩,⟨(jointC h 32 0 42 0 (by decide)),⟨(jointC h 32 1 42 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 59 0 (by decide)),⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩,⟨(jointC h 35 0 59 0 (by decide)),⟨(jointC h 35 0 61 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138552290541646) (.fork (leaf 138552693194836) (leaf 138552827412566))) (.fork (leaf 138555109113976) (.fork (leaf 2236427) (leaf 2433035)))) (.fork (.fork (leaf 2433163) (.fork (leaf 2482187) (leaf 2727947))) (.fork (leaf 3285131) (.fork (leaf 3678219) (leaf 3678347))))) :=
  ⟨⟨⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩,⟨(jointC h 59 0 61 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 19 0 (by decide)),⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 19932512272) (leaf 30133059600)))) (.fork (.fork (leaf 2236563) (.fork (leaf 3350675) (leaf 3678355))) (.fork (leaf 4071571) (.fork (leaf 2236451) (leaf 2433059))))) :=
  ⟨⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 7 0 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433187) (.fork (leaf 2482211) (leaf 2727971))) (.fork (leaf 3580067) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 3940515) (.fork (leaf 4137123) (leaf 4169891))) (.fork (leaf 19932758062) (.fork (leaf 30133305390) (leaf 30670176302))))) :=
  ⟨⟨⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 47 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩,⟨(endpointC h 22 0 19 0 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280789038) (.fork (leaf 19932807220) (leaf 30133354548))) (.fork (leaf 19932823606) (.fork (leaf 30133370934) (leaf 32280854582)))) (.fork (.fork (leaf 17516986432) (.fork (leaf 18322292800) (leaf 19932905536))) (.fork (leaf 20335558720) (.fork (leaf 22080389184) (leaf 22348824640))))) :=
  ⟨⟨⟨(endpointC h 22 0 47 1 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩,⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 1 0 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩,⟨(endpointC h 31 0 22 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22885695552) (.fork (leaf 26912227392) (leaf 27449098304))) (.fork (leaf 28925493312) (.fork (leaf 30133452864) (leaf 30670323776)))) (.fork (.fork (leaf 32280936512) (.fork (leaf 33354678336) (leaf 33891549248))) (.fork (leaf 34159984704) (.fork (leaf 2236483) (leaf 2433091))))) :=
  ⟨⟨⟨(endpointC h 31 0 41 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 47 1 (by decide)),⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩⟩,⟨(endpointC h 31 0 61 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2695235) (.fork (leaf 2728003) (leaf 2744387)))) (.fork (.fork (leaf 3285059) (.fork (leaf 3350723) (leaf 3580099))) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3743939))))) :=
  ⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩,⟨(endpointC h 32 0 31 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491))) (.fork (leaf 4137155) (.fork (leaf 4169923) (leaf 19932971080)))) (.fork (.fork (leaf 30133518408) (.fork (leaf 19933020238) (leaf 30133567566))) (.fork (leaf 19933069396) (.fork (leaf 30133616724) (leaf 33891713108))))) :=
  ⟨⟨⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩,⟨(endpointC h 32 1 59 1 (by decide)),⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 31 1 (by decide)),⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933085782) (.fork (leaf 30133633110) (leaf 33891729494))) (.fork (leaf 18322751608) (.fork (leaf 19933364344) (leaf 22080847992)))) (.fork (.fork (leaf 26912686200) (.fork (leaf 30133911672) (leaf 32281395320))) (.fork (leaf 33355137144) (.fork (leaf 18322784380) (leaf 19933397116))))) :=
  ⟨⟨⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 59 1 (by decide))⟩⟩,⟨(endpointC h 59 0 7 0 (by decide)),⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 7 1 (by decide)),⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩,⟨(endpointC h 59 0 55 1 (by decide)),⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20201832572) (.fork (leaf 20336050300) (leaf 20738703484))) (.fork (leaf 22080880764) (.fork (leaf 22483533948) (leaf 25704759420)))) (.fork (.fork (leaf 26912718972) (.fork (leaf 27449589884) (leaf 30133944444))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 21 0 (by decide)),⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩⟩,⟨(endpointC h 61 0 35 0 (by decide)),⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022507954179) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))))) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4342021) (leaf 4374789))) (.fork (leaf 21441483431939) (.fork (leaf 648721082183211673325238550535) (leaf 4210951)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 44535522664463) (.fork (leaf 4260111) (leaf 44531361898505))) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448230117843501064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4342033) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 30238247673863) (.fork (leaf 48930482233365) (leaf 698225385127853240133640929290))) (.fork (leaf 4292891) (.fork (leaf 18143888236565) (leaf 51129505521691)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 18144022454287) (leaf 18144022437905))) (.fork (leaf 18143888220177) (.fork (leaf 713101823203226734181224775704) (leaf 4260129)))))) (.fork (.fork (.fork (.fork (leaf 4342049) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 31339772715047) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872))) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4358441) (leaf 58827026571307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))) (.fork (.fork (leaf 95111044505613) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 25841409253391))))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 747749031476021552104815771662) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (leaf 4358447) (.fork (leaf 26941189365801) (leaf 26941189365777)))))) (.fork (.fork (.fork (.fork (leaf 26941055115281) (.fork (leaf 762625470141591779518863147028) (leaf 31339772813353))) (.fork (leaf 31339772715033) (.fork (leaf 31339638497305) (leaf 69823216672815)))) (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 46734412161093) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 42336097181701) (.fork (leaf 46734143692805) (leaf 46734412128261))) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 44535388905541) (leaf 48933972287557)))) (.fork (.fork (leaf 51132995575877) (.fork (leaf 4391237) (leaf 47834058006599))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089))))) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (.fork (leaf 4292939) (leaf 822053845287203943693542785036))) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))) (.fork (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))) (.fork (leaf 4342093) (.fork (leaf 4391245) (leaf 43435743043599)))))) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849414) (leaf 4211023))) (.fork (leaf 44535523156041) (.fork (leaf 44535523155985) (leaf 44535523123217)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 44535388905489) (leaf 53331750395921))) (.fork (leaf 63227757764691) (.fork (leaf 51133264076821) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (leaf 48934106603593) (.fork (leaf 53332287348809) (leaf 48934106505241))) (.fork (leaf 53332287332425) (.fork (leaf 48933972287513) (leaf 51133398212635)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 861672762837928402911926845468) (leaf 4342109))) (.fork (leaf 69825364418639) (.fork (leaf 4366867) (leaf 124801348558915))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 57731273269289))) (.fork (leaf 57731139051561) (.fork (leaf 59930564993069) (leaf 59930162339885))))) (.fork (.fork (.fork (leaf 69826438094895) (.fork (leaf 64329148440629) (leaf 69826975031351))) (.fork (leaf 4301323) (.fork (leaf 69827243696219) (leaf 69827243696187)))) (.fork (.fork (leaf 137997233119347) (.fork (leaf 69827243630683) (leaf 69827243630651))) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291)))))) (.fork (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 945862961526514563876414799934) (leaf 4235779))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4571523) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 78624276406403))) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 84122371432583)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 85221614641283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 980510172086854270676569718796)))) (.fork (.fork (leaf 4440461) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414901474535384244131266576) (leaf 4506001))) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 4473237)))) (.fork (.fork (leaf 4522389) (.fork (leaf 100615985504407) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 101717107744919))))) (.fork (.fork (.fork (leaf 119309428007049) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)))) (.fork (.fork (leaf 106115288539289) (.fork (leaf 4473241) (leaf 4538777))) (.fork (leaf 4571545) (.fork (leaf 87421577420827) (leaf 1015176725534081272640691126410)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 106113677910169) (.fork (leaf 123705863954585) (leaf 123705863954577))))) (.fork (.fork (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 123708011454621))) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806583574659) (.fork (leaf 99517413499013) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 105015642808487) (leaf 4506023))) (.fork (leaf 129204361732267) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 130303739125805) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 103915459813421))))) (.fork (.fork (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (leaf 4440493) (.fork (leaf 4506029) (leaf 131403384971407)))) (.fork (.fork (leaf 131404458745999) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 132503030833297) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756))) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 136905640845493))))) (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 135801968418967))) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830362490931464203714614) (leaf 106115691389111)))) (.fork (.fork (leaf 136905775063223) (.fork (leaf 4407735) (leaf 136901614297269))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 136901614297241)))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136901614280857))) (.fork (leaf 136902151184537) (.fork (leaf 138001528610971) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139100905971885) (.fork (leaf 106115691405495) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167))) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))) (.fork (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 125907571875973) (leaf 113812943986823))) (.fork (leaf 127007083520135) (.fork (leaf 114912858284231) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441495734758279361364040))) (.fork (leaf 132506789224649) (.fork (leaf 4506057) (leaf 1134023806189555049689116655690)))) (.fork (.fork (leaf 4506059) (.fork (leaf 131406606491847) (leaf 131406606491791))) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 123710025113807) (leaf 132507191877839)))))) (.fork (.fork (.fork (.fork (leaf 4506063) (.fork (leaf 132505178595529) (leaf 132506252353743))) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353737)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 123709890961621))) (.fork (leaf 135804653068439) (.fork (leaf 123709622509781) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 136903761928345) (.fork (leaf 122610379350171) (leaf 139103322218715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (.fork (leaf 1178595087880760525202285363292) (leaf 141304224555229)))) (.fork (.fork (leaf 4489693) (.fork (leaf 4587997) (leaf 123710025195735))) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4538847)))) (.fork (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))))) (.fork (.fork (.fork (.fork (leaf 4424161) (.fork (leaf 4489697) (leaf 4538849))) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))) (.fork (.fork (.fork (leaf 135805726941411) (.fork (leaf 135805190037671) (leaf 136905372803303))) (.fork (leaf 132506789404873) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 1208304440340565946931072008296) (leaf 141303956250857))) (.fork (leaf 4506089) (.fork (leaf 138004750229731) (leaf 138004481728683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507192090831) (leaf 132507192090799)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423))) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 132507192074449) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4506097) (leaf 4530727))) (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (.fork (leaf 139104933028083) (leaf 136905641320661))) (.fork (leaf 136905641320629) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 141304224751861))))) (.fork (.fork (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606)))) (.fork (.fork (leaf 4456951) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177874552))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 139105067229371))) (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699))))) (.fork (.fork (.fork (leaf 139105066770555) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4555261) (leaf 4432411))) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224751809)))))) (.fork (.fork (.fork (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745)))) (.fork (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927))) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1318945))) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (leaf 1400875) (.fork (leaf 1515577) (leaf 1548349))) (.fork (leaf 1564735) (.fork (leaf 1597507) (leaf 1613893))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (leaf 1712209) (.fork (leaf 1777753) (leaf 1794139))) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297))))) (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2105473) (.fork (leaf 96216998600721) (leaf 137998441078801))) (.fork (leaf 137998977949721) (.fork (leaf 9663807499) (leaf 9664815120)))))) (.fork (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 12885426187) (leaf 12886040640))) (.fork (leaf 548875) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672))) (.fork (leaf 105562780467216) (.fork (leaf 136349106503696) (leaf 138548129792016))))) (.fork (.fork (.fork (leaf 12886106176) (.fork (leaf 13422977096) (leaf 16644202616))) (.fork (leaf 16912638076) (.fork (leaf 11678277678) (leaf 12080930868)))) (.fork (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 548899))) (.fork (leaf 1335363) (.fork (leaf 16643981347) (leaf 16644333688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 116559910174766)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 105565196386356))) (.fork (leaf 12080144436) (.fork (leaf 136351522422836) (leaf 138550545711156))))) (.fork (.fork (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 136351656640566))) (.fork (leaf 138550679928886) (.fork (leaf 12885450816) (leaf 13087801408)))) (.fork (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (leaf 117660629778496) (.fork (leaf 136352327729216) (leaf 138551351017536)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13825065027) (leaf 14228676692))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 16912449603) (leaf 16913031292))) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 136353267253326))))) (.fork (.fork (.fork (leaf 138552290541646) (.fork (leaf 138552693194836) (leaf 138552827412566))) (.fork (leaf 138555109113976) (.fork (leaf 2236427) (leaf 2433035)))) (.fork (.fork (leaf 2433163) (.fork (leaf 2482187) (leaf 2727947))) (.fork (leaf 3285131) (.fork (leaf 3678219) (leaf 3678347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 19932512272) (leaf 30133059600)))) (.fork (.fork (leaf 2236563) (.fork (leaf 3350675) (leaf 3678355))) (.fork (leaf 4071571) (.fork (leaf 2236451) (leaf 2433059))))) (.fork (.fork (.fork (leaf 2433187) (.fork (leaf 2482211) (leaf 2727971))) (.fork (leaf 3580067) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 3940515) (.fork (leaf 4137123) (leaf 4169891))) (.fork (leaf 19932758062) (.fork (leaf 30133305390) (leaf 30670176302)))))) (.fork (.fork (.fork (.fork (leaf 32280789038) (.fork (leaf 19932807220) (leaf 30133354548))) (.fork (leaf 19932823606) (.fork (leaf 30133370934) (leaf 32280854582)))) (.fork (.fork (leaf 17516986432) (.fork (leaf 18322292800) (leaf 19932905536))) (.fork (leaf 20335558720) (.fork (leaf 22080389184) (leaf 22348824640))))) (.fork (.fork (.fork (leaf 22885695552) (.fork (leaf 26912227392) (leaf 27449098304))) (.fork (leaf 28925493312) (.fork (leaf 30133452864) (leaf 30670323776)))) (.fork (.fork (leaf 32280936512) (.fork (leaf 33354678336) (leaf 33891549248))) (.fork (leaf 34159984704) (.fork (leaf 2236483) (leaf 2433091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2695235) (.fork (leaf 2728003) (leaf 2744387)))) (.fork (.fork (leaf 3285059) (.fork (leaf 3350723) (leaf 3580099))) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3743939))))) (.fork (.fork (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491))) (.fork (leaf 4137155) (.fork (leaf 4169923) (leaf 19932971080)))) (.fork (.fork (leaf 30133518408) (.fork (leaf 19933020238) (leaf 30133567566))) (.fork (leaf 19933069396) (.fork (leaf 30133616724) (leaf 33891713108)))))) (.fork (.fork (.fork (.fork (leaf 19933085782) (.fork (leaf 30133633110) (leaf 33891729494))) (.fork (leaf 18322751608) (.fork (leaf 19933364344) (leaf 22080847992)))) (.fork (.fork (leaf 26912686200) (.fork (leaf 30133911672) (leaf 32281395320))) (.fork (leaf 33355137144) (.fork (leaf 18322784380) (leaf 19933397116))))) (.fork (.fork (.fork (leaf 20201832572) (.fork (leaf 20336050300) (leaf 20738703484))) (.fork (leaf 22080880764) (.fork (leaf 22483533948) (leaf 25704759420)))) (.fork (.fork (leaf 26912718972) (.fork (leaf 27449589884) (leaf 30133944444))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,26611551472501694385986224773140491,297767599082865471574570125480465272845,26611551468874179003327384360587279,180786690887057399296261342489443831830,32886730854116157514563312765433374896712696565786,334986226631124635566015799560618381345,43567269502090665129625028923592740,4753999269073820604872522731559,180786691055414826934773596026428461096,334986226631124635566015735788138663977,145237708842,120540925998,147387617330,146314006579,146311647286,334985983202574757716887362800646361143,3288099320137791868688260272184,3288099321908733349556975439929,3268289863133344097525284802618,37930847710032401535036,2177964678688214697677821434983189379027016,751328401830199965595201289394025873053751355124289617,43242750948432238402841872903016534,337644439144637868223602263186231660650,271180767438245461506337321580575330421,40242836246231324739646833957539959,148459851896,36348583891762914624395108503523449,297766625527204496884829701561064099962,119868560981113789883192320217172907677320764339102613551162497132207816321930984443646076,22068687848796335998934887491473535,41657524977320113908159717963498964063937754140803,329669314529129430118844100839923421318,2177964678688214697677821434996383518560391,329669314529127012267078770800868200584,44542568424457712653901311507501194,334986226591504507170974256626002563216,149534249107,496666123911652981540449466717225121499037424241746940151053650282157809373333,26611551472501694331934218119286937,148460834970,41216362196644038415060470910029979,180786690877146625427060612515202601120,43486615319706200879726026239840427,495761498214525943484622577458471004991926881931065728108453303961880100114608,45110475893359959425771834543509684,45434994447018386152554990564085941,138791063734,138792112312,41944676733798531495709248820711609,42269195287456958222492404841287867,145236660412,145237971133,145239281854,145239806143,489429118334320719326476280154182127258208050200144404898587551281663238770880,489429118334360214047396039215808385031201179644663509762545467336447350837441,44218049870799285927118155486924995,44217673442718436314202398311977156,140939399365,42593713841115384949275560861864134,143086883015,143085048008,143085572298,143087014091,143087538380,147384471758,147385389263,147384340688,148458672337,148457951442,148461097171,148459786452,148459983062,500284626700319112647436059998746618619452111262548207777286699782405094674647,44867086978116139380684467528077528,149531955417,149534314714,150607007963,150605697244,150605435101,507521632277651374861409246561789612860281485304150743029752798782899665277150,507521632277690869582329005623415870633274614748669847893710714837683777343711,42269848960903835281478738002481376,43243404621879115461828206064210145,43567923175537542188611362084786402,127616597381139409817474135336864092387,41945350216704183943947613135671524,167492788613715547790515867301322297573,44217990394058842542234905365319910,44867027501375695995801217406472423,365495397822535349400557752906525301043957303842054266690995378980829401485544,26936753373896771997326899487871209,2931508511770125558515583160554,37159692081219339868212979138924779,2852329916837526664636671987948,2674044787859293618926168248557,4753999269073784576075503767791,4516285765982939033117443494128,3941850147122770305940413681906,2931567749578026538715247284467,2931509719957967308410813944052,3248480404358026903089242706165,3248480404358026903088705835254,4516285765982939033117445460216,4575694797429831507103957061881,3288099321908679299764377227516,4753999269073820613670764810493,4753999269073820613670763237630,4753999269073820613668615753983,4892646137688395506226247962880,4971874301383395579727426818306,3446574990340905884941785370883,4714380351523042100809141457156,4734189810298395324043813130501,4833217761362263787724288037126,3307908780684086572792722690312,2931567748397308810611199840524,3248480404358026903089244672269,3248461060364195340917863092494,3248480403177309174984658391311,3248480404357900795702069694736,24014927634359034497631122274652433,297767842709465202789816258641805709586,4753981135186490356633856151827,4753981135186526394226968138004,354244615838900883189965544579389296919,38944771949623418457329287430148377,285803330275256584802972368094839116058,26936753373896771997313699174060316,38944762012251852933385782236811551,38944762046103104066194100110496033,10986125392613375762481839445478491177377764888587490824482,33270079911962207119345133649133642825662879770595433691692657408006199859946630451491,13470597561009150779875443102776468853170016548,10986125390056506204159271931894597133396866912175551680808,334986226591506927531586890074628559145,38944762046106646003185838929744170,26611383109028836191610010159288624,265862475865002155865607695309296111922,4516285765982921018718397141303,60668581112232381681842144953609831217031139583101666813415737,337644682622694467902191211262225813820,372204042546194121397460360335843201342,180786690887019922300633359198328099140,253903155390880391863926667976828752197,353595011675925481313622101479824363848,2931567749430452586125570871626,285803329839493228493781202322612228428,297767842749079284194486322639906279758,297767842749079285079930038177964757328,337644682622678750243096641806947717457,2700651025271695116664775025046064295481683,2931567749430542671314674815316,2931530272730134617810258923863,265862475864986437616253205729169936731,3248480404210543035688134414684,180786690857339584945564070951157764445,297767842709465202494686367860962365791,22068687851214777970012093631697248,3248480403915305045320213467490,200727545010089187232423986059018801507,334986226591504507318584238012697940324,110356576607101798487359663146360226311469650940262,200727545178486508242608070025156170089,329669314529127008725411999445253886314,334986226591506929154738201590283112811,334986226591503298392206174830169166188,3049094187148236516265884678856758157971821,329669071219445975590504187168913101167,334985658654310537019091836544430641520,329669314647975300667699457731209990513,11330096293040006539402480719477573655202959731,3248480404358008888690196353397,981963251557380512979798223152356209550915619462842559710473033177372931003009677182444540279,271182714529760371142984030935738749305,26611551472501694385977413647634811,11683460271360928952060639893885310,138253991962742876746046859520825102720,496666123911652981540449466717225433731251598223400445602447701752502759494018,225985959905795665316196373805097718148,334986226591506924726925142144591860101,354245183993966258135752028319805182343,334986226591504507170451836862151266696,289791500574969112473386983034631885194,289791500535351403996074101564446773644,34238985495088146722386423364817293,615378959296248039395660176,329669314608361218967827416766899294610,362234832558000212017263669949102100884,507521632277662897611792601351945460019907985528767282477789915748684560372120,297767599320549959117363138262976172442,200727545634048443732645679314963468701,200727463880430218673145489740817437087,993845963730354090201080174089524756296421469681979809,24015403000916416018380011912565154,180786690857339584946068513695331815843,904032306555553959089378854991524403604803207920095656,2700646372324623240917706738804126041772459,24016086405474498940258565040116141,372203474579310141894088338353777873327,119868560936649626953495251882225766803266871313600562491731837397482894587488008402145713,2700651024622568841397317967286723029668274,26936109645077081469344695127151029,499380001003192075997998763438266273946098211796984204336916388364302941458871,353584951561122601090581810463697342905,2439314166502383281487968004011423127998906,329669314529129430709572300759698510267,329669314647975301553575556216891380156,27098557110553226165562959485931965,40891843652658051298895665718628800,297767842709465203527830141179799802305,24014927634359919941346655232823749,180789044280397931634582743388680098247,24502874167286566609022247913329097,24014917721167018437698118224187850,35537247862103076625400500556861900,36348583901434320983109773805228494,4061278193373396540548176279436919848924168754668280947717246932348764578659996112,69180182231464535837998306656496593911606955135034824889496053749300169280353604119616522221859934673,354245183993957793293813470082250150355,36997502145959058920225662143009237,346274602856122751956330644648507904470,359053624936848659371364825,2703702151933648721566110945755,162184233775764140360870569237741703645,334986226591504511303098972332470571487,196739779833645886687998519554443842017,2931567749135250637747737104866,271180037271510610378578591138880164324,433342325110035181889103843352225179664773530822243861555933200082614428668389,329669314608361220001169399044191556072,22068687851210498055109441380159977,2700651025271695116663889076865795320353258,334986226591490000208748862462601466347,334986226591490000208748882253810766316,297766625527204496884829701559185052141,24015403025095965428340726094664175,40242836246231619959596413208760817,297767842154864438560044946779058639347,36348613544294975482225925896016373,14632392687034358401342551702646743100251062873213267556684446344375117547938117882358,297767842749079284046912354657067078135,112497825749077833014131803464053098886557636612058702289572345,329669314529122176121204561909292470778,24015403025095670316473141196263932,38944762031595994230822947792097789,24014927624687332720740317417148927]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1684654718238451249308862281404953114797187014453525495979458922450493369686744392003759518846000959563421114199141954871343022966222135273455196219031869791834093095282142322067275176321042718635401322581324498343945094970494749953421418521657358458451154036339801334297963892708868403929517496737994364577473179199624263516509235969935245542527343308406743670500619378722354839831209812880501333290274185919977349002916864439195888379852368688763756736894629675142134311487120606251007455386794695513941743849146077880319494620370396019873460571973849805310547663300310789810439744385100723969169960728861140193865654125236136418169130720200557790527389133083157583594948765284779962057105262265869919861893442804495237754245673071711723986256137914272886994927968421475112548578533816220094445457645060282670248172844039996396886207253470854954650786488339213667022786295825180841717402998005306383040880589593519736458177011010589616792830292926711436449432335381521989518225626828305733692403358128375216510458818480171260482922864350335167592617444800016737134851311707770590829879999193971508151957579289263557938307857295042556900110121003320009984138930329750758135018797195317521216835027563536364848704186598194261771773950048738100877925718613503486133433975636550543328372469068156343287084754418429732098098094428134536190958735298347475946848301545702817786692496102929253064094072704331223155472206054416474733643699541426336297212811297603346500670204133099604056895063098521603319554251135013366384043795775553325555267981060132694534050201282079026911126684405893305744945770555119719213883128012243042098357651142538464825243278499912618795799632183457678194954037285410338122224208263805133498770261913183589231435998544498779625661505369694705970778623419740276806287789360124789501826996834327531260595682940969749878596681425796625202783623748795799700983113480022837324658691625446686309031976811815461972707875038449163584709359893843644883831631265786083823693155576578441261679267262296888949651714547475928804275821901524938374163619772395904029659813920168126867073152909050398173005749688331501557820737174153275429504219584530952836783398268588982427289989643405808405549853020168010616842154470182355124906994480946712972328747979377023655082198509935236810675989407242672791232329352268284033437488902621670856926360328230380602911341164255955878749158779781650329329670597456113096436187196895947833179641754509260276243388791441430275049264360332136864241806345571615729779777815170778973006276856985339503674454842254600846386851864641749037508759655707791005620875148690112225110335074622454386686120245375825670073440282882297510619449592527803247052278724132336849572281124605501714676112438486095855495703072590318684049784964195150183997999294177100956566910483925046522961189514156736723991783486535842066883877496243660959744419590633993402687266402687328835772369456016887279740381359268172890936606982651825614693647630734432713043263141914722586060221586195978053729271623448434399392451064504816756457946203926008229622212532744175779017936713087319607515009798051138419599935558594475938363010806599364608106507614798124987766790919952176588592788665082845659591524477678627168575974171507923629095741092577005714661781772192733569606503243747903040216982576010045876859873530230242237965781045817931856988918177335796611595692994012024352275169629635557732823395381290523188222904424910093832059352324034254184245563801071741967758325732459833147253110202909930422549565994729566343520834015004454525808424011544826812466282709841495663730383627742480775895353107640665171758712295106435688370298460543061454412198993090776036353463900957584829331817477016822787266915398466476221971302516675747279058987372885371286653675190101514267723652318373438388063591096060395446794168092977246620832832910596590926894308328839421921843049157957848197275869186541101659645829900403071646166897030074224309856992051242025766124486106609641000771904537250216440701849871132004517125850744282075224473152294439413970266819774943207783892528343998067901733109588089325355775481414076728128704431093701914833687681987585494520364999097724517944649138710908518)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [904041075565377933208449875214025093337189220350169601,334985658654310538347041256861419180546,334986226631124635566015729183552705027,5387822154583283352093532557829,329669314529127012267511116365095768583,334986226591506928859320080425771864585,6794624082069071378408971651600285636096213562630155426063444928631310,271180036964489387983389212711083315727,329669071140206931710737561194981757459,334986226631124636893911086512998191636,40242806545342525758679089252143639,40242766921589419978316412020593177,271182714549567412066698020513477562907,181244044981035924937849545678570439377933604229664,34888101777375073651259213396513313,265862475835275876673440246468148990499,271180036974392908297564157524103139876,18724891110393855936869728456295805868443133671887798742713494240977166180727767625000354979516969,4753995645838190659735691203114,4753999269073820598275452965420,180786691055414826935007816193742737968,297767842749137313962173570723803566644,297766625527204496884775658363656606261,297767274722806825130981431734324695606,366887455101423618998540908547455062584,136649413183,23366286704125035495188702297232109,297767842749079284046912370050229867264,9913345703617263347456106178294885757834522602336409932505585620600663541891585165433142564197336,372869224510927030865977468956069336031,271182714648602611815201425556213863392,9913345703617749118440638456512125449532266349770279511093436494218737158795923980401818646713330,366887455101423618998540908547455063028,359086538053597608091554808,42269383501496202284133504157651964,9913345703617263391922081230782396508963745450032607802329891662205230519537379321752134629823485,1481004571665624801012252206145619009737727]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4018866990872706795666536640711224784489829786618832928790651743528995214757258824509663953956795446185105245477376631063978376148489727038342280739319646106600461412117656000840417109525320993896272552903464385680251201468146247620789769424226070127202452454059496685852778100472013536572128910108993282892629614557039251980755604830075912383283724421111192728924115168127036548078881143912715677334821456751416876615860504178405421341699709669153838446038317011904833838724479961925828789314961596797046772611160259682334983426742696154371247576340471606142131072276365355109747411586745275638102417432883263178930538063367186757917715383832622653574404371695009812852941936882379013806819580825983204211401679017014381467333158897357065629012083680440435260745757062938700060824069064962725469535158941623885741289899241882426534817293606238932149855331399150561046035469040022151749381318441292863316132662885376979745430256748920833196218168131733073824094470432712109503607245466000899643608382128904947257059957275655518084137302836874748727316729854918521600439047013351619039743179824920402082219889598067537324185871339856769895749382130597005080853343843228058007080177615157753918038163833032558172473023902679678022570973021781872516527850133314040594593646430526869807814671658821270853919014363190645059978498541730858588136628155085258820954225124738705715833033889706397176650173612149220320467178286948060360457410179809149063169341519715284116897007574010051679226550487227047556325918888933369922959867632529471223637944113169353804768801544366109069236309727950540594691988196719068239321674678357836521230832712280962676440334907425224253201943223869245943915583259089267427946302465584605267222391582650598607075364733897918203502573367425013987214718030082260783333562772244762123801962366810035154652636816577247763951488992704404592167864101897337218931397231129669935958458474904679840603059509767899538676489114339464695834392248769943375980359604533451445001044750063719224233711014380687965656403908617189712638999393773676372278933987220286484895179171377677259279430041064039683063836483690414478499584164702311105804570680619303932602391634376477422102813394402011708184863026675283503592994975192531691753529659495305153754853520565897801017217172914622184075866615434981028602255639221562758311163946904119263233809105056466131431655337294905956890190883206052822327331781017669696721693731547365917830441117731895153366807699563025397626826612159391944322790647815561910639603793675437539672099353349035064036961164251322498229819846025193662836082137642455494442778877980404299062706914512363177581482198598593067210075796773068061645149922331664447514441172288397101451682731726623462495436426730217435388562772971547265404075626204449874901063884363143945868771579891077489357855379198403906146516638519695797869997333939560403950542134446987569928569717005298916935466)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [271182714549567408672370972777689912363,1426203646406363384273394832528,21905774902143333542426947486848145,32291636405231357677767748917236882,2931508511770089520916028691604,40242806535670677038394628600501397,36348583891762914606380709994042518,5159816296010221388152397010073,5318272621038750063339484910746,5278658539781617894542712935579,40242766921589124632237455900677276,15577564092362419610404890259657885,1341079759840499971006083886958106937775303147144090783,1341079759528382104999911124495221279551628607582901408,110356576607101798487359603907814437536325272081569,13731926382360396385415947527518626607452636124319827104931,7405832655301804404521746210157450099587636540951109178532,26773830569670458164952863059580070,38944762041267400859782167568880809,297766625527204496294479848006830003372,1807694918770379624425913676453740622091438,180786690887057399443330880924664698031,334986226631124635565961692585094026418,44217198072534424908549013467731124,329668746621658110020739245842059760821,38944732330706458010655569989899446,297767842749079285079984109962943009976,2341268975356205881830385299460412090520766,328339924254255804863683548356645459135,38944762046103104012139896580641984,1595404420867097256681728889255074673556724579534214341,26611551483382469574447648922145992,334986226591506928859320078226748609737,2945649676994536185011346741735456353883338,33103358707245695955364507380618443,329668746621656897552262067939249231053,40891873363220765341770689896256719,329668746621656901094343174866144335056,8444846463303832178748121162158422185360116479736318916971678086178213418634588430166927372227793,38944762012252443301271327436412117,334986226591504508646749811319785657559,329669314529127012709926804134576002264,40288013329350044783834,18032255958131419380012099778473396368614695872526978852356881311561838049700400436443,2297891170954439507351533884638,44715231907040337171679,190364379786527528689797573576860951731489330009312,365495397822535349400557752906525301043960626912043728980677638498480102348001,38944762031595994212790944479876322,11330145295695090796410666288185233365271647463,297767274564311812705121484557294507241,38944762041267400769710189517477098,26611551468874179039356176816116971,32845032139940486225907026182091564369244659601602103403557383636755962826551251473644,4061289051753199111245573617777171790809767694549430732098004463173593193965196525,297767842154860811782640174700135716085,37930847780401145713913,738879960763306634642957847150235496851514386709752166679254963454,14632392687034358401342551702646743100251419734137104883269849654593423391896836019455,110356576601626706992982892282038783147858070869250,2416733410593332912086616511750,36348465030176330060011453984806151,297767842471780716280275101165505484041,34888131550802225155689387042215178,279012968018579149858978596800956255695851553713946336542291081111180804394823524561720587,167499441897775266683442361944012002572,2060145019929749903983484867853,181448059778648693757498328056246408462,329669071140206929201836254181430138127,13731926382360396385415947527508707368446312877937839838480,980554908393378670689491457299,38944732321035051327637748905186581,329669071140206931710287196826682004758,341258444614200913996833975057638725687079334980982039,26936109643867417779956117622101273,8032388858218151860399957738624283,1069699889406013868998261839134,297766625527204496884811687158528087329,18057427754244192947184215041286117716361464657384984914203829982526095920155128060788497017738531,126334734440788222753530115045590913861388903619524779243443196898882973058683939698545956,4753995642296361760984998614331,220660366912704817580584099726724830525,271180037271510610378452472757127746878,119868560936649626953495251882225766803266871625832776665713490902934288638958353352267072,24015393153007870083274670648595778,337644439194155469795017474182196630851,40242806535669791162333526314456388,40891843652659379212262995627087173,272033990181696795770819910,3248459852176353591022632310090,38944732330706457938608985564255566,38944762046103104012137697557386577,2373975297808347677849115158994580443403603,4753999269073784576075235333465,196734181383506071096749467152341538148,1003517202593926744819528910456505890689733549656347382578688960729584112301440554722998236261803220538728,25513157709174282682218376104739414928141933905928956340704622,3248480404210452950499029423472,40891873363221060489675868712211826,271180767448148981820602349378037618035,12163321420428110762377733169304316075284819795064770696565,167499604147192101635728553459038295415,33103358709663842742498945082856826,1372178694547539134130469141122355186406781,28272950399513259553072184683217065051975896376401761914883242158204261775,6179743457450343389432583006567978625705726640518607541659,51428197159741119317551268021589025749693207008684907493201313,3307929331389984325761059296676,6179743456352477431069733557916255890072583836082033431982,167502930581200879143429508103073469873,334986226591490001536914435769689183666,175401428183101427229613827673078337083423846733237,1484751216796856746489698829498650162331813920358536633,149842696375717287821747499979434070165038707854285904431897648509288530471061457866549443919523124666,11240887842467731721292809595148685108961514948,20447055900917699587797170893100490,304682514591680189624489419,2700651024622608473612610544094904795534822,3397349891858669931220410188394244089429325443761148990825057412748790,51428197189678519258094462420809054953802602506884388331361788,3046612409795499084417534156545265782373475815955495487900641593246320580715679647862081009434746960566691349048018081279]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 38771323672927167822519033328776715970895411785486271495086008113982649508756315140479517477202521448091621837923279405600917430836849305231043638058176394265636501011978345748010753624156853421178453538666535143641665883276228189848633205235735407150271004507186093585483520391790982110927742706591669839458668290038499151158230748201654868246298069281142538384606576396490319918185264168238669527969301251788873595425606077803194486337393637278539311422805302113498657436034208601346544014615138916528819446176191560153179524369210777083992802891891470510307906138998089491046696989600364992333270434163484354153940960161609908391454415779150530935329416681767862687737927566470858185683378483037903649299252979471557878704637761938996022413186764320451293920618784701746732173415112514653087076833954989201025282328099043634073350772543194300563654335212616817976199707075820461904096349411496856193532030082866008141157941947419201327185417090723302700746767430834307114215231126829646506991829145215278322253258290180174240934664543611050143595470228895966804468700173378444497861488027856051905261941111139649259100139615420335164483621876007464580740784643594702390160900429184698861831558488119763726040485246851517880373792186979828987855063544190076876733276514356356621986207783602844042400233031725194750109882399642895665196012696248169854783735841904272533124258142405075968429728323358912880567031994955382997128316036110542221861021397174617376791757403174721662036767549471312073905856853537045897600579180935187525849702501820535483793338706400004571117022753455277530661830866865532487882682778053972325156302758668428592766018100085208135188294916798928257660442621299696991690373486105990487965914057239526949596545953018822973065798382327502725087172331298944903154762185670786246152795543899638619655844514167236194236392641787089837048339803584569862947770296487391892786551879126167601581525913263988348592504932623856698928428054588359060515894968505960829537688201707330679787318808490793890824680848657479552827862623809984190739446733337793787947617272741714419312437932039874302321374462555058306158111194385233318860347527059480289637094389663878620034373511074576673929349747049194061138635613460606181208143656152001872862971525555934004120958452523471317671292070733529483675169840203214083923323503474757366734535072667595576338624321224543464535359558656253442501033677259655109966133464699586434219684791260857974701836883963773732626987031731813115881574949001092379947792718291981939431048973698738007271654452415794170183405994318514052960589568113158122923738278950447708164937747284491147955362544155583511350986053457832517913236179909954888621558647443180337520928952990887676674984572373477301284749170061372233261120936533132936563153341401921464409886570096490940691701437165189193248217677501145868287640183038162820383025291223073319219728349530369953177912262761379407070247794779591389174634161994873387094300202593623422723921583410455249960707149941518624434805528557737801926529397332644021620399016242533982676416359688053939488854232217971402191749833922831055602583396420181970789601388762494553250919925682613638652997222279776105356095967663301798460195405436721433507710101387193005177712614628977725694881372176977783040976068203904462303621547545932277539249748480978958766639979227835086150924416334686395122725609351329761767992225021170461181373)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [334986226591503298392764623382986364454,507521632277651374861409246561789925092495659285804248481146850253244615399111,297767842709465203527704007399515887304,19982823543020884728025437075257976329993197260,10544766659305177203909880124860000036937766334167423391441,2700651024622568840187506703956555796485855,1034939616673089504013034207003096597127251990765211552326354361151694436357581745907046651732,180786690857339584946068480707029899093,2700651024622568861949056900735418999674710,271182714648602610782129703237834250071,18191468797051895911004568048350727486977611400218141512512072095101206351736808743510270121645913,180786690857339584503274565343962732378,2177973983284185192088931905767614252423004,329668746621658106478640128922217879390,1377623211525729327059155471279942472177506,2744207168399913752238682650976444156221283,9247955383469784293679673724718273345668686128277456025336383346174208578347194859925045484175683682224412516,8578357880238647214931390148830292504964154378800289417009218540839257848098011346777513788544870,153394307976346467834933171720440367020645950176249780878210183858194039227646611808810129711409141610,279012968018579149858978596800956255695851553713957225578032551142011632382261341144487787,8141604117560938647612656664960098464539896412902682367853,3248480405686282557185776162670,8378056120748947789546832987374069079753249435075201824914993812412397205339686643308909358585711,8378056120748947789546832987374069079753249435075201824914988495256985532724340391980616925681521,1022711928802361790716166136154061166962066581428874036742508838032053490998743449153734547314,1022711928802361790716166136154061166962066581428874085749151362946924720694002956862868264819,1022711928802361790716166136154061166962066581430078347767943499536629311136700844017356740468,1022711928802361790716166136154061166962066581428874036742508838012241612600701438197302925173,1022711928802361790716166136154061166962066581430078347767943337198117063197536030288949385079,8378056120748947789546832987374069079753249435075201824963999790728902952644150973877850554341240,8378056120748947789546832987374069079753249435065336109000072931183030961974402150254381029758841,676471545173438046968700378184683276651333606406184182965760365401152914068606902995547041232450939361146,676471545173438046968639536387502740366638278784236313552078531642516138801478116796347492057017040869243,8378056120748947789546832987374069079753249435075201824963999790566663487692007324807529442154364,68633035741175380291967655832568373901338619372133068233189243878693844373350176487175829324782737277,8378056120748947789546832987374069079753249435075201824914991818489273889549942404300425826244479,8378056120748947789546832987374069079753249435075201824963999790728922764521220688199107452442496,8478221260739914251314054831259546289601681381789642393923380172945331178338214820808430106810241,8378056120748947789546832987374069079753249435075201824963999790566673391212321607849728635148162,8378056120748947789546832987374069079753249435075202984624528185885475052617347786807525630908291,1227449572302004688763024986246765644961967165581279351990840330443405446524786738528486681347653579675524,1034939118742739422631006964012488170251900007878898180658768916312132064013171118485855639429,36348583891762914732481497681368967,329669314529127012710233048909237196680,1022711929166627076438436696028203135728351576541431143929321515159069963106161762418953394057,70273907754918977420541717078764955061767597512059753067199086482633489066498329459802310695454873482,38944732330706458010653372845954956,334985983202589265859902573448995280782,11330123517623202208156931598945993977303734159,38944762046103104120243892710250384,38944762046103104066183100967589778,334986307721145343909444280301251205011,13618563398933241006334653783550469118072483268161661124549296392932143546154149819719394498713493,329668746621658108987397322946716899227,40891873363220765035453339414566812,8478221260739914251295958562496585408359233409255041730442489247608620026709594837024060706232221,101247788698507841154367541994595316036013583491739690013038501,21696115886713367581569410883856090192613504910596813965334442,980516218044207988565208045483,329669314529129430709013854405904570284,2967419103708201272164256520233660759250861,8578357880238647214931390148830292504964154378800289417009218540839257848098011346777513788544942,10147006840937625291182491090059607602467245618239240121670070979084073157453772068911253525442180477312145330,5578674011799635060269926326030392955152717933605306328047241111758936893733394235255510836731597323810271796532799969279]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 12039179731114194891479740991904600047291214876072863636624754625022416065269810738207445941262423924773272859433717852430664996979261855702367723262312809110659908312092420043879054264741817925154036289489773150653177668970327707583856399907555938630368349188620944585467635389952804868217826737309083794555068547438072392452807454515194544065186868493532695704907409400952422980158796879299166083159959936955217045114896115789352108189391827764763403301918095885924554236280005884415617618504383933709008831946276446390370507353652408578692362470939412898366659526925328528700215522830466082191926784947921130670243100739528429024731605873210961693148757253305013216800111075998062544398479391251656957244097669156513808890534276261491312942241981860399244491640468267107204992900370519815454699544998635035443210582454375900451000953646018662028607000724096437104951088409014524827744127263507092133598516339274587379688885508013320540822202734459483007582633443123384655294914771724758966368228091152514236901853427243923411667726250007263561250544999106601747315464708528913982439885390690415379801680547828946302339140543977150087087556773906929476007424428138513242507215064674327297759477469949175225705666090885513107604635291373110237144216486201693416378866980796940435082816545706975869214127156803893144301138288292180315363433786437808620925341842232944786652487059685478573942049173417096941608459809347126261728693492385032351787976638128071399555472390034276296307743016150901361467695887035120601938767008748483506442442040072701200441142608651522831983680978604477910420217176352800378512986916739876991725154918629837833128577535217376445792368590797034878897273195025064751359673688011327773740322376492408462017528944853218032900201597887105074807425604994716950269765663904403007712288281078883819793164052166929989601483601454598371412577156136358250232082474458914440750319782614823866403561749620709597251801788531867688316923252884784571879606420763240871917150988447132434234814972191999750333826105575433802184788966692883636515679670167301615728813023301925167602518874788273614327083162772095923750242455766925124450476303544839770505193509165675521246828908257519320237577149584366757691803710454737325602831631460615217339295356848693916418345995547576135004782404210318788273517417464500188102720700309095488184091787431381863714970306508414231528560986531302027038365024733076910702806643386885991513023308955857878766213337320394671120001112681117022126191604109819912392665525517760432199288342122224912904997887405889892129988775660601826255633328571263092886277276273948221571367500263660469912733906357566804413820942783619223470260265598485545828503759070288286820802116916243808546475857999177301585600911055007828576506955858990501442407879959952440821539056395747471607379519797778322708620168274637721538075307875699448602591461680642464318762442378435693261159271669335500932573564380042287607078098718821443591633229537315749061765338831866228588732754738959729805897879569023233135497853)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4991221952191944512710008150484261402023959380688185678189795904176683413558210556720779823250047033428514955,69453588600582905957958332983985830770790898798946564410616707957369453449267105465435109318518217115,40891873363220617479515155763829148,1075146929833914002445119207641093043779891682671727479015657043602228112310818717184271506727698402744733,1786180747928998828288885705880514810455083358285957221017004190975073874785638815,60127351070439651250991029225071395812860605331446284165777533655900130292435669879069578154372788642676784339360,609280023460930726649170916807160815676752854087913290794652820334067799506617499599704658359612837304737,4991221952191944512710008150484261402023959380688185678189795904176694305252408038133320795087116523804924322,492563259969041623048118511413277633454476184526205968419785730842458235649987035981220280538334309881722204495911332,492563259969041623048118511413277633454476184526232934948471110767077071284950785841295937613700312988522761500596645,40888090232356409448120386768767069405380275246597617075730808047016282575454873831950897654556187514339648969126,4753995645838190659735422769575,40888090232356409448120386768767069405380275246597617075730808047015390523868861124085174564169306719642091362728,40888090232356409448120386768767069405380275246597617075730808047015390523868861124085174563431274802915183794601,329669314529125802308349581039601457578,4753995642296253656997729049003,610791223395184869629294092685171173381360354944497331963954379373330125676011761667225299579192114693874313962035628,993848158881901505218739533760214541955515054213405101,5659071313056983831223479762338423850433010874745848779884881813658475236812010445719789362759854602006441877995593505200,41657524977319447509379147341180510025884494830001,1676260544721728074391595157166590254883226663133911474,1484780446829603364548063131017383164029153170867788211,492563259969041623048118511413277633454476184526205966774281173521252193495017853423869775555598444248142341147302325,8378056120748947789546832987374069079753249435075201824963999790728982185643106386436909179181494,69453588600582905957958332987519524900347667458113159412102544989024421243018343381678321721103456695,334986226591503298244632217834930051512,40888090232356409448120386768767069405380275246597617075730808047015479748627726729517802367960340258799965280699,8578357880239132985905971322821796092282615289547077689646126834611710565605474111901505475942844,9247955383469784293679673724718273345668686128277456025336383346174208578347194859925045484175683682224413117,8807603649199690563447909375132483297698308147695476340735191093693843432875228946266202820910125292615473598,18724243324995177737478020296751554793241263427312228477418110240762930288042116644919686667442623,1047162827177569240103929191898049159735241002039508764525606084775774510475155791210898102720,135618023157807479528903316880071547623824097578735033509385769435309611075729979153996556174408915393,18324967985304011680782540161110428625277642413272281961711201212033595663634328981620089728801219,38483182627596004222761568586244569989184862911520599514445833866639794023556722979608678671505026081185689868740,568964344695389652982646557434261006725002202337737451667053918655016854035247867343096963178878415772101,4035080688742879937803966569085677140538655077562901024710508826272686796561731055942374732214652800578031700150203816390,492563259969059544833811521087244242368245153273478898362887290877564726998986308717857492997076225279744794846927303,38182550829014213366999733361342824082512305121133548794022449961091979833655372387854266448576168635761640446409,38483182627598191940741679764299051287819364524148235589641030150449039012536905481011245126450672889897785858507,4697654129892361845431943840136107411132325530326916802931770874485595087127770669048784249778195944100174284,4697654129345215359223824290313057860007917827651054372348252143703332851791456586548846881858068119906523597,38483182632078228237778483938394991911996562911118959210568937374939200060071809783577516479611075193649821227470,568964344695389652982646557433356381027835669560990803346673544374913182280047550436538700803816594446799,8478221260739914251314053947836013900409516590140892022464122259203382740528735760005329460500944,4697654129345215359223824290313057859676391360192486902106560784592772126190698449016871527796994505139395025,4660951431708335000429666502501550107602413890292996424596160496797188938250435798544515125663960959107045842,568963797548903444863096719557894374163956697746341369264887451734999565503568307890168962568909374986707,4660951431708335000429666502553424963580731545842756225880052679515453891380642771234192123299506041185737172,69453655358323932248858222343712006938549589465582078770009042118403048577130034639541358079386950102,30659551882742680023324827100415768212385920441746679273253924192951166988201223297499,1110982845708758872300775971913212214066590429350170166467527531656948735117565130625407604412744965659100,4660951431708335000429666502501550107602413890292996424596160496797188938250435798544515125663960959107045853,69453588600580915815080203152332388737268841728232804877685621843858435788047936853053343996189972958,40242766921588976751982916153121253,329669314608361218967845431165408778726,2700651025271695108202441393321888502421992,43567457720965612307584063237167594,1340496007769735236526585371028999614926652450727403584617210309482805417641076276901307324907,402582038136814802204465646,4660951429520617020308539858290421063817619828897964588231955625444366880634173432238861871167330828163324401,8478221260739914251310435445047347769302529996859370525343707572182581472902502710505082175199730,8807603649199423508030417095430777366155711224544040715965351157731977015345160529862179971581162165370984947,86604097263473775149686687594759074573994845903354,2466267942587107575626064828926,2347254009948526312694158039551]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 149353331314225344101750016578195779528692081951844497332442025784747799307227771532060075198144509023924706933791035828337610123468674069181445248032650730465239894889576585342736229394597849214122886538605675633569750228728279685756665406016705477910127357821612078661385924889034629653600049690633228597671621540506279855565997606011800730272281283713103973821939735070815845374762875950971264038620481564539442846015977543339471796262509545212519418709747582563310101579547070577921273804091704586709296378896752430552821654027259350784304717226050784984604272180467345597027275105285288810424325645582647392851774278114587034200865143021456078654005757415408093133313156678798452464345182857333008651467973398584182829205430663835815263708366872823790590191891881318071096636711784784661960752141620466716366904547951953230256938714224264887500049746060383933484155965324071081426455462771710882354082591974996655094794693701549945673932337024394206532135025413112114497880615130302055811371357709558491638186300186909615084519418705839035626972624595540407325361647475239572313480563926866090919161781575986266780250731723716956087296855776122687483788675814088457344730610434179645554837321401478435761423083800596957824662097814146138823204684770474816484330976619212466579230411368267005877766626474784580589132788359460042986890088477841550786601451903269033155482376108993336442193780721581245563868794503021119781707235683067617419306399984926249715457462005710198912904465725696883057832848080402969840230002347102100550423003264016653917395908236518308848854655095605272831076272781618982234808113706797758791960764982651608163329024924584942084182702919421426445551901777547276709703843725339997202903480791780115739845674674479633163433219254888345501755373804299254167871803725418927165391211087016103177496166939116753215983186485842235558294909676187867734348158187239881884181435215140023114511269243744660886628398321850390755570728601324711634750548788494753128744586915861135200709943410470221815126848691587708664426722291121856559558960717100576211079106659085270918569369266340310214568825474537096344043273178069802620120091393120045444802708911690370930067767310412851958787980664828929032139227570294648543979988094859627006827326017456162180152210243593845786856546035830967846127342477949846372327814311740430848370736471882849474034186090422698589825725617623968077793474021254229828698321659637359955040599707208963650754387866776612858543082443640252334833732779933868549209137891018194521688734919068730216273948669515557662323905738584606685563385597848531251018635321505631848950096710751122990791049018890218271224188019994535819583657310914032817149049330444511959287568351891757145956618098058211279858016599975639741092699047354988365445879267759664585475740919545056280269433361027867986776431463038357511275142382729608590714116703971755544439111883984638477286777617734951223984670893432482757862143362766274726984814884085853417332177615799174921377834840485241365826767687200711042352038785119845585541501259178677770530063008588)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1043086268001515612744005156834008088510096063601777312359311651179093466114503509952460233438,334985658634514376574805911455626173153,312791155594311392868219118861840041056202226957798220757633820550863641602790139629581483123992897486258783771532002,38182514110632894630367558519115129354793941638332125906796180483640253486155148838030394863209455840104246516456,8478221260739914251339387663618455666821205503443106766738500158623246693507392645321788527581929,8478221260739914251339382583717464855629052833105456010151610109217946020722563465855130929306346,8478221262730057129443889134729534166614838025672348718123763542083930843138464971710602349222635,76360514105272211220683451775855209823452497783870203985494591048625969477951136370356845623901575224130969639660,69453588567981377546764732654549784774915186315331454011240231539519999611887138344482827037336247021,69453588600582905957973156185518431005011226284678385350613512641275746558505921287547289376309484271,38182514110632894630367558519115129354793941638332125906673547912738959485992477438166500780888557385776743160560,138898899244981997111905223568430736044482203311275538212544499702726322838239031025700593306850925298,80569065710903095666541050932119707808159231777579902809380205248175129632492659383499252387468895376149131139828,9853439018090896117324948448524685715077059992762455478644579234793494658435310606509660169191498465539103477,9633263150955849252210309642575685368760589753802300490765770706212350062330816064934938388092926399629859574,9780047062379213828953402179875018932971569913109070482684976391933113126400479092651419575491974443569355511,4660951429520617020308539858290421063817619828897964588231955625399792614156018434792563689919472058067163896,38182514110632894630367558519115129354793941638332125906673544921410617105218186275706434497824616772967443045113,1191613656427159821394105909754956327813134447411587430870981052047152172863324985375794335305034461453051,38182514110632894630367558519115129354793941638332125906747143623506893923768306353335856285724198557395479272188,1034939118742665313880447425535502868545437475292859096186149121695433403017342489231173458685,4660951431708335000429666502523782188735978599814322053717828575105016775306238786840090981793480279997913854,38182514110632894630367558519115129354793941638332125906796180482544127258156971811636908067885606966940307397375,9780047062379213828953402179875018932971569913109070482684976391933162139689306255633623529776689938048326400,69453588567981377546764731749924087608382409568683133630865951435848244411570231786220451975514921732,75759287204082110081217729935105294088789549440059968814515668993024546282978190913078996474762401653604854373125,8807603649199690563447909375184358153676558400085952212732925534288910509721709653526829532853525096136022792,75759287204082110081217729935105294086076003632385016431337520900164812739888893300708709933642262329582132763401,5255594769605904364089741223436143226005989776907500631559699050715609777661795643297864275285440241991828505750069680906,2562385146628543879675666754671338616213274377430767824306770743818391347392593638576351925802210382497249418826639055627,8807603649199690563447909375132482393072610981162699594086870713319563329203473745949296262647750230794148620,8807608129509460690444832490096806709558593034964713934487218822356490079241192925337383640628742432957242125,1128900803646213903036765989616886137805554063474538021429343279471186132399047005267559883028933417999118,4660951429520617020308539858290421063817619828897964588216985464039376526333958584899188136597549750167902992,38182514110632894630367558519115129354793941638332125906796180483274878076822423108479473655030385085190263380753,568963797548903444864311035827600427271081597339402869219042382832656464940137456389132475271123484908306,38182514110632894630367558519115129354793941638332125906796180482544127258156971324670905856504789166852422081299,4660951429520617020308539858290421063817619828897964588231955625845807516797078294130050746073759593097435924,8478221260739914251314054941687487838250701980745736190355787412163074733064399703408817687599893,75759250501384473033984948595996449087456149059202714031461199581162523357815971891903224451725400137788721044246,8807603649199690563447909375184357249050928636712459395370762896037828282333680718638973260283295312872839959,72151925796941501976124067759237357709906808794081148758485024512453962989054760680763575960491209637689332701976,8807603649199423508030416731121060954756506597176412916546610247322988376397853865888918677730209584283491097,91052789640353611266256701162333485896841674006578634451401744021684475610537876641807937430775503642,271182714648640091909936496013044620063,38182514110632894630367558519115129354793941638332125906796180483640565712924140740599184514286470166955522366245,69453588567981377546764731749924020205223125639396975888742753559564518146141181500528306696956779308,69453588567981377546764731749924020205223125639396975888742753559564518146141181500528306696956779310,1568534717457428492554578770783996843954052052998527796,4660951429520617020325947264367912043132079393295475670884784675579249501693726398883795722709845059248954166,69453588567981377546616492543972027665278840088617301855784871916410545613722456105980189735701814071,315254232085266466592862830971086898489776267239285912603581677924887160416689333553867714437438959432993942785858360,312791155594304672813139242864319618903602343569748124616041870930326846391768224793840016799236139016549812282694457,568963797548903444861882306920218850633964258005952936802589670750126883865095772960423519483029862062906,4660951429520617020308539858290432824393435201584766458286814582695814673757340269102400287253137262167300924,4660951429520617020325947446589464230889116876865234446565908844635568735584075094547151504103869885561543485,4660951429520617020308539858290432824393435201584766458286814582695814673757340269102399549221220535259732798,4660951429520617020308539858290432824393435201584766458286814582785039432622945701730204078286676420041218880,8478221260739914251325813198233003621882410115686328827278903368359054865891550138862013429947205,69453588567981377546616497971947187888725163575344800583742708900634240005283302823692611527932746566,4660951429520617020308539858290421063817619828897964588231955625444350544421861816974008939363636332082600776,568963797548903444861882306920217415016799295519771067897581233403244204874750803820701676830755584580426,573444107586085859280251988563604039166915359138865502310690695758892269552934990595198695354939685837644,68633035741175380291967655832568373901338619372136053350105086286316436092396184166468116685055433563,568963797548903444863096608377584953272801342964204759281456413336789644138548945401508887362234323409759,8378056120748947789546832987374069079753249435074836449554667065080580709890162563462180171258720,15577653234929713199536579652262759,4697654129345215404044088389617349773220101637719598884096368650646894522662771775928261732129643200426122090,4697654129345482414646789007857384339963359098869935598476256471076880179424161566025306493575076002236832620,4697654129345482414642313098729696257423262119920388695941450020808893868986753801365113436036953512337316717,4660951431708335045249930601872549120055116891618122324444659420142958213667254228716461311841523080364137327,568963797815958866833471362742789790551032152330697091587973507825553204457818241049842864988781826644848,591068576128544784188575245221981600208728822921924148407629879068494642866969373689610908354542330186879558972709745,4697654129345215404044088389617343442717496478317195007740379582566284720027187014140260967297224356550253428,573444107586085863258959533805238679284901936076749726127564575625929499140740155186420169409893922610037,69453588600580915815080210389337966069531055701419367920679862673232477390583189319152344490760575863,8478221260740217808178798779022971927592863355862450987991837892525125368671914138739198979578744,69453588567983864284600744929484535140657602186677704781981834851958806419098299256644317618632760185,69453588567983864284600751263852118254262721783997157132937578907967012205301716492367750027836234618,4697654129345482414642313098729697162048959286453165442589770401183173972658509001682019994299328574158642043,568963797815958866335844569481827040098540576757605616835101227107601494717155061254769629265980767181692,171958756401428790525760741338336541474565981202024488298958723721551530367840489802052342012811787621820144403111155591993727870,70000501414317121494171397985808912387368811634655687620108450535346965700228892985290075534212045695,69453588600580915815080215817313247594637634630952025468239671613624548986461877837905068088874867584,4660951429520617020308539858290421063817619828897964588231955625444394103223527077582407817166089088405707649,591068576128544786376126343181919841601166099342555280625264995443839814245735041109478785265255632835118588800113538,4697654129345215395893955191333737333223861558579263353876002040324332281324708498241362512073227082104150915,173312846941673343172192844214115037437520404438880698537169765052919889336738065504243077917961364239695789684425898839500757896,171958756401428790525760741338336541474565981202024483775609274166004885292463685734220290444186436757041911914790269929903987595,21806570415000647221131701268633179683557801619175269865693852244727877103572146722801370244053465741428283699017233275166515928353577876,8807603649199423508030416731121073619516293888581954520262890239577996847433100307470033033975941553392294806,8807608129509460690444832490111597338271635202569988197786703300391262137218346098430304376737109327480986525,8478221260739914251320385444050004425221930225764046581598281337746673808436022467704857531882403,315254232085266466592862761703408297472239730384989014968459424368766532583096095038203961994223990918949175224802215,38182514110632894630510173915724022776297456336884791934581401543569838711066626374401859587101383018562659130281,568963797815958862357137024226622793424530098250072025477256418910690827260951165816005041111872024189866,573444107586118458819188111310715198866815319030233141321361426372280864988468298660616715067730065202092,568963797815958862357137024232955394335818578321818920297442229801858607361481932360796364065253401664430,69453588567981377546616492543972041155126004550449345150759031107701125222912049568345134724768963503,8478221260739914251302292930106673769686997259356439095996207902642588227635233120490477464951740,4660951431708335037097310665856688591312947545112765231841677693662838471803510499505275155136979049709149117,620620080775840645785402429889902671636191101254925012301153687879104651312602388578159950328290996169879042075499454,2817357366990848387946719104738858701546014979656388895366608720545259529982339226030227138570873942373809859390200715343044821490627,4660951429520617020308539858290421063817619828897964588231955625399792612826465831299336380620792365393746884,1022711928802361790716166136154061166962066581429944543302734571965362571901646171131349146566,69453588567984361729268803578452767399260246500319655139188768563405857111294194482039538762446379975,568963797815958864843874860220803005403118286014341105784781802055996247211220381399624690757435817827272,69453588567981377546616492543972027665278840088617301855784871916410545613722456105890097950871362513,568963797815958864843874860223518870224538870730561041398615515520117657873882323500093005809608135121874,4660951429520617020308539858290421063817619828897964588231955625310556964925118928640701023567900863052749779,69453588567983864284600721408995310284892676084512491946968320033304734561036647229989242432085138388,568963797548940114993997755078657109348291819828305482866563622675993515248837545359827667158942032698325,8478221260739914251314053064169838695784703687521383961637555635460192347420490531366281142180822,4697654129345215379595180642881136392063237364893753005172155938255525296771483398602057300501423311485508567,8478221264222026838673243760411843760469663685110457252392950501952390191662302930093650925951963,41731720415032274063398048388407325783904221856408584607612273859408031740285615211035770711428471188383751144013306825645032,41649088418932290277850351283814325501240549117127918019954313604129770080494642508847091201368841907078165872922239279668207,4697654129345482414643307745202516738756536238957578722837610221174173292509139979832318044653965655914159089,24957445384501127260144400007683601758207961065742505682557377949509716985060142912484359539309198922914828259843512828271602,581529036347038422503889909,52380593884679411052993578894484755719552842546534191475514643890104468280647039249298255785127832715584995874161594100297358189599709803223541103041535]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9239505268436102838093274753824958441033178684887616798483370794802246861461005943176173316494291969176582019878182070667024567408363408175229272321543297731127022605032640178646302285143820334166831414787115569178833816580672340767121337974422334171649254684471186527631145397035140526287970865085256032642119847832317706850518110285510536497013720261321174904698791427124802975702487966733651529256860893896288513510412248677844402649622924880588083862404876220751465941662298334579729661581045666732132866177464498124036970449070556823059979508504178792290218993751259131769909498768689223290205731373127734221030980872058847015073139092465179947014113516176477557949176618437062871380007682803661847140719911831360250573783582195824537054312814332730571705909886886637503597022926117834958332158441606628690184565910640496949402648352357229118006120028584671532094223624119439122965860129086924761675212865344975256154922556084361622730411240495969592642423791514420172861340475841119132813806135601156766141906816058147414176244750591465642636858338774932019499264588496583210822446771394595737032603016878622130652139899489884898233526936046456919165588357381824200354366930165363807672259710211976613529621586813641754306336855729912422844763185743462176977915827207067963766462391678049839206206748386775567780396135150470804196579626534668009134963293064882776179962494695553063858194749727393132871652972908974480155429228337019188849563468595595066771066261931467508394114560926931920541672296209521006556416031710498235345047740827172921992387407281364679961869885725952554465538183401627620531516509103391849503227297844771169123807280084842797273178712289873223270524878238738448580272014502947120601844640237273576656206512862049862888580732223375883972694050222106292522099618814717718003335586584813896896833476118827889572301743456242973627305016933412532302921275775761537170769573658899033991621961053779991653664711541697544864424714783547742879429937192234620739245441910626654339216366182494620435086086198869408848120029416355630256375025806543214270629938186318246524644363469353031151814467687547065370795337705373224002930172671269969388150216480137044653607542679336744426727516352939639421235291235935417284136913646632249092097111931218221917841367944808063173360990241410028937609020082488902521191031579582136696830657991060320484449170414081736608231703947405038407839742634201930733792482696968551617745241445706218664078593028990561530799794110541521577238584804299970302053499325759062130817600961678540994416089368776210392528317316624886960387885718961355099729971951701942726790169293601831759347339899035291514897495930678049286365568515272687437412008961788861014832494044575226691887026722949762060283417029663588360351489125753544397607111125496496535055964012388410936121253545108353285382818833741165854067600144519674255450125770461635597460224777298078703619202571380989828796279497746293791706809344116895793991769263691453834417031442322238417162419705245971450427174901217777273222260273129041860315676896500258018196657871449476192018911001090586764186755335649161228070845934324690995488854300522261120138894507686102795719565576159416516339913040565126608493517426043053388634832266193391649756626811267373979089127641889762811455717400062734143018257392004301329242669145155117048937312714788141188459437178042627865726094646759524052735008361711526263919647620616622279963885669362931334771410839799695944526224952981)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1034939118742665313878901191711006349608941119222019675176090072043711937662818247857370406204,4660951431708335037097310665619544581315799722830540141590443725072053720642556086038455948478152282673880381,69453588567981377546616492543972027665278840088617301855784871917740098128061030405520688165293235520,40891804032533493234227030160842053,8378056123733009010183673413863040087886656115027403931118008494789145644991536911678577970355530,38182514110632894630367558519115225697431021171382406826285585062175043081058466092583796126400624759890195357003,69453588600580916179345470780101275336728209996803816417350982236841068169255991771592061979036065100,69453588600580915815080224863349120734052671408126346326700240527153664339808861908695495127894957390,8478221260739914251328527075324503220212650060647469950119214383624655816611224925987198893923664,8478221260739914251328527075324503220212650060647469950119214383543476660595046829080413923810642,8478221260739914251335764080901835482426623247210512944360043757585079195847512928080908494413143,8478221260739914251328527075324503220212650060647469950119214383543476660595046829080413923810648,4697654129345482414646789007857353577609700486553667662479175163064888991511881477232120341671762092428991834,561516770812731963036705353451901460004778168927883217616733740939326532811016717386847116521002637119608492673572188,4697654129345482414642313098729668213695123489942929839935679190127546124734769377320218611284309414072393053,4660951429520783902469729596642083285890393301689549197244500315096030919994616878843895483504360226342149470,591068576128544784188575245221981600149419751528661283204032685148981902869889470854795722997462678629182545097497951,1786180746603593928590711683517545242169434901196749887183751090073647654022454624,4697654129345215379595180642688456544333218938619124067748611507542130883279760624477169733888970803562782049,75759250501384473033984948595996449071171781988146822127167429282620132624568778119699260242685783259996097715555,75759287204082110081238104770777766607878481622713509660061447389006150751626217617026723971151720830522286513508,8807603649199690563447909375132451634363276675753756771305243139149116829143424926845166428003104244723981669,8807608129509460690444832490096775950849258729555771111705591248186043579181144106233253805984096446887075174,72151925796941501976124067759237357709903054001425679259136549034507194919899917357499158657241230008492524412263,8807603649199690563447909375184326490341594331303516572589135321867381782273631899534843425638649326802673000,8478221260739914251297769801620841105803264017754537224595689543947845041788244005235096968863082,173312846941673343172192844214115037384547024598412197161338625598605205507020715383530418773710381923279529908031193875321298283,8807603649199423508030416731121042860696545121597696252202203905118661449949170563383388284734935731546463597,4697654129345482414643307745202516735001743583488079374362132274406104137665816715415014794674336459105869166,4660951429520617020327936618118293090000033168596042088717237750726584661284614312431212594961520442147446162,1075146929833914002445119207609429708748419743764397715215382466979429207321875984964043157650217547963797,661253098997355487175688009239054134295849168574136609022413972228930694671506210206850083050481764651525460663049627,2562385146628543879675666754671338616213274377430767824306770743818391350681819816229953750722328946337107864574285159897,75759287204082110081238104770777766637732013295384295917513744581066562821614009281748332326195508133467068145115,8478221260739914251304102181501006838052730222144879812660220073049323948950316399804096754851295,69453588596506843862411212885293824085767484908424865811603050511994629606059236076921439112518540787,169708030595535468367513555393143632376072857852847365644265214045136817106988321769056405875666010878543625967057070693806961470146328239606,312791155594304672812605233874171289984010564939640505837522924382168161618730698213831951834776914099262852354383359]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 63304654862226481012328634159453319807826706374470644531920863231587570676509424963147468324428482653699963253746717723230175201158133546646770860576881606643421881214184731840684029388416515864107907565982277961374892482069621143843967195662905757963559394209830031935665853736581334722721739339175492786370640500166857026433561634091682580819775718564198431102052489934752383534513189272224195420386861601051776772603458827904370670383159934894496625201849260262079594412802526982771875358895445314549271872027234576082045039769647467290159555933699561880320340199447607876239788190441591008417219841587818342742382002773507957951337323642324060954994522583563699641440415963347686956110769428367514170845728830487600084773998950145858633486169427580377450159683060939689020860377429860766815264142910946519167067180775446665106345107313733452262720491675856523747192230720439557429932050104815363865554288881383512826574189329625228061245736584264172152060067038191593781188565758114892880058891684020740456007419230112396979864090051324085264580423546724176998324876307957161312946057173942496903570777566196855788484212760312144283044947629739865062913652399195804357508663937245731410809934494465041514311274021175250904106355004614454750425972624565320815714722216823039475936632584309385319062054915675053888557523042061982864851175681020391992648120495503892036297757578584584357569814071090041415932409586055530259118352266813738382679472199655745887589166176437819023201814126526728104002709736096486108289650584513707253865515260890407631401417635832602970315529028127326522204844607223245152063991599510704597502118169039800670661461332709101739744936216227381435553635448496636106354840864531920522796505492927421167860449670886315998841393243521072814253397327969834881026512126992867924392300348455191560346289251376478523832482772400814915854830904654734408846151947500584229810785302735777146572448215866043292179743041493555543522211541078172037832333402520048510591482094800424394467643269990203985749331262952517072544033803963125646001124760161935582081038616791500143323822556593157833497074976754933914750661450557304774376771956551082157199932290815163051844648000802107013570938110931638976824524761330679979000234848138395333836384799379043460112386643244259327914037200401315979282125541158015036943121768072422837880085857495357490645820932940875022290317484257725039403135307768117326760035873840312131010505140315117909296337009186380764939986074676540286213517327197428156279640238783825497695499720642308579463318493791449652982613173662839297065096219416983806172195284784169971722478441031538137692757862757886642348082363327481459331930378824802373273647706234391645718557245104007902970658554701270677792219956074016550266459014664969318929387301922210906551543477135852476384393470627504576722416062503515824335499332613558933550430696952787133886012041335855588839867052127672201303318896622942156661660315402915028408196543237166219982715451493345008)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [126335341643391761948108055628784954786247695217531698629893807622522396800724232631853021]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 478 s7 7680 (Replay.Compact.unpack 478 7680 20229467098857358214229790437852540435276258779465414308814067799797356373231538898522739078788934688675635731992705571305450069754044254960336826882207928282927457499228867351425783499411060205151333452996553980095948703360173565214934049956573547953324968527858955858097771968839837839839580868212948348655064368110609890655421983881805663334946001262953914657208823752104024779280540713537608816276394068829371175754969250986639902359736525541024541014425907145902777949637147657547130441914066183916147069856423562840978336942959165780924659934084655837884205047881612966888357285245840948671574133254701645240990852573935618259221697013367778806855383722961241277546547434923629401317076000736671258326427955715226058324181024015853840186647761141392715579006466740687632892818807681347521396089172688263710081569012762936646542227140657090011825153196742294792494178922318042964769619205176321411796013285134818768161962276732963141559742426628437881432993583883956109950889506789310609858541965983503980322305701561023166458433779142011749739630728609095031652477919475418562650888802818126657651446633906211938901661286155239639957432984374552508481009194479684729465627291616227865664589784939056463709412098242106599726211283121252420757801751291446186024896464683440744392268313804695169747049378543963501066779472674637025775844988572961031342926472029840835361565464798359944767752085816757989522251811508333242840147343681850192486188935649517776016629349764005955072962344496730336962961771109737241360621557035330479138866754622994260319986878123074594760550744882710577802162525445842576009739442453321205791998289922856975043848407115591447568035961576540223437224368304903871513881228615429454239478790172039593492219259499438517353494930693633428776578265538964670240165223785770888241834919102248318603786445537087360815844304634889002465351809857294322518521883123178878218160631028968222181934748163014878086997965606827457005185123447354257789102806921505805490521242070788489624891536368707216467368926165835205713273834159077693195885272787718353787236194731664199883405955721173873173043335657442200482758867919560026163433151883557359728145362493937379965491032243800933884185568139375413877194606105931406674238563090526189591892459803377245179691979787355513728068629952156860839332259478447693066108926803634575570613991147143627483174168090356142280729428132984585944639301479368822301259165880248700029000189448904590647984644528918188732746724856208948019884503743245468962423891573115106373641537208124098823990168991395645703140416167748140524142017587725309034788808074318117482619363136369503715854976813017040991340915219924)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32570059061724203403044916048043613716350725222858368972325087156726562816008 := by
  have h := step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))) 8157
  rw [show get s8 8157 = 32570059061724203403044916048043613716350725222858368972325087156726562816008 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32570059061724203403044916048043613716350725222858368972325087156726562816008)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32570059061724203403044916048043613716350725222858368972325087156726562816008 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32570059061724203403044916048043613716350725222858368972325087156726562816008 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=64 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b38,b49,b56,b60,b61,b62,b63,b65,b76,b77,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = false := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b38 b49 b56 b60 b61 b62 b63 b65 b76 b77 b86 b112 b113 b120 b125 b127

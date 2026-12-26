import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360486915)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4342021)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 13745036271623) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 653673446877058986332691415044) (leaf 653673446877058981934644903940)) (.fork (leaf 4227337) (leaf 14844413698051))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 20, 36, 68] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43433863553039))) (.fork (.fork (leaf 43433863536647) (leaf 668530539777937239348428750854)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4309263)) (.fork (leaf 4342031) (leaf 4374799))) (.fork (.fork (leaf 44532435656719) (leaf 79716807745551)) (.fork (leaf 79720028971023) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4374801) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 31339638366229)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854))) (.fork (.fork (leaf 688339999733882083300511727622) (leaf 31339772583959)) (.fork (leaf 48934106112023) (.fork (leaf 4260119) (leaf 4325655))))) (.fork (.fork (.fork (leaf 4374807) (leaf 18143619768341)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 51129505521691) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 18144022454287)) (.fork (leaf 34636831121435) (leaf 52231030431771))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53328528777233) (leaf 53330676293661))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 713101822022495500225963294736)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 54428443107331)) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (.fork (leaf 30239724199943) (leaf 727958917284696616160911966214)) (.fork (leaf 727958917284660587363893002246) (.fork (leaf 34638307647527) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4309287) (leaf 4358439)) (.fork (leaf 4374823) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 96210421866511)) (.fork (leaf 61027123585039) (leaf 96211495673871))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (leaf 4358447))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 98410250559539))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4210995) (.fork (leaf 99513654485043) (leaf 99513654485013)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 66528305684533) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 65424633258007) (leaf 100613300346919))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528439902263) (leaf 4210999)) (.fork (leaf 4358455) (leaf 4374839))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (leaf 34638576050203))) (.fork (.fork (leaf 67624193450011) (leaf 35738222026797)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 35738356244535)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 34638576148527) (leaf 69823216705591))))) (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 4227393)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412128261)) (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868))) (.fork (.fork (leaf 51132995575877) (leaf 4243781)) (.fork (leaf 4309317) (.fork (leaf 4342085) (leaf 4391237)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 807196751205662003570263212038) (leaf 52232641437767)) (.fork (leaf 4211015) (leaf 4342087))) (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 817101480593356629586108497930) (.fork (leaf 44535523156043) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4342091) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4243789)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 61029271330891) (leaf 52232104534031))) (.fork (.fork (leaf 61029271330831) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))))) (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4342095) (leaf 4391247)) (.fork (leaf 53331750412365) (.fork (leaf 62127843434573) (leaf 62128917192783)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 62128917192781) (leaf 53331750395921))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192721)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 4211027) (leaf 4391251))))) (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 53332555800661) (leaf 4342101))) (.fork (.fork (leaf 4391253) (leaf 846815668756404478836625424406)) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 53332287348761)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769369) (leaf 52233044189211)) (.fork (leaf 51133398278171) (.fork (leaf 67626206978075) (leaf 52232909840411))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 53332555817045) (leaf 53332555817037))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 861672762837914890463374573596) (leaf 4227421)) (.fork (leaf 4243805) (leaf 53332690034767))) (.fork (.fork (leaf 69825498701915) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 53332689936415))))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 70927023611999)) (.fork (leaf 53332690018337) (leaf 53332689952801))) (.fork (.fork (leaf 53332555800609) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 64328477483107) (leaf 881482221023039860632889884708)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 65427854876711)) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 70926621089897) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 62129722712109) (leaf 59930564993069))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792233005))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929871)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897103)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (.fork (leaf 69826438324303) (leaf 69826438324271)) (.fork (leaf 69826438094895) (.fork (leaf 70927023743087) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 62129856913457) (leaf 62129722695761)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 64329148555315))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 65428660183123)) (.fork (leaf 63228563054643) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 921101138278638931019851006004) (leaf 4243829))) (.fork (.fork (leaf 4276597) (leaf 69827109511283)) (.fork (leaf 66528440377399) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975260727) (leaf 69826975031351)))) (.fork (.fork (leaf 70927023808631) (leaf 66528440295481)) (.fork (leaf 66528306077785) (.fork (leaf 66528306077753) (leaf 66527500640313)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (leaf 69827377979507))) (.fork (.fork (leaf 69827377979499) (leaf 137997233135739)) (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630683)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4358525) (leaf 4391293))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243532351)) (.fork (leaf 69826975096895) (leaf 69826438225983))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (.fork (leaf 4260223) (leaf 4292991)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358527) (leaf 4391295)) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889525345) (leaf 70926889394241)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926084087873) (leaf 107211310260227)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (.fork (leaf 4473221) (leaf 4538757)) (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 91818415939715)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4505991) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 110512261111941))) (.fork (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)) (.fork (leaf 114912455172233) (.fork (leaf 128106594902153) (leaf 4456841)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 88520417992845) (leaf 88520417992841)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114909770817679) (leaf 114910844559503)) (.fork (leaf 114909770817677) (leaf 88520417943569))) (.fork (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 88, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 99516339626117) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452539333066965942292) (leaf 1000319631452557349114944307220))))) (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 1005271995260933923337441165334) (.fork (leaf 4407703) (leaf 87421711769627)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 102814874558491) (leaf 120407060602907)) (.fork (leaf 1015176725534081272640691126410) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 88521223397525)) (.fork (leaf 103914654638235) (.fork (leaf 121506840682651) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4522397)) (.fork (leaf 88521357615247) (leaf 87421577519247))) (.fork (.fork (leaf 105014032031887) (leaf 106113677910161)) (.fork (leaf 106113677893777) (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1030033819615609698666218192928) (leaf 4489633)) (.fork (leaf 4538785) (leaf 4571553))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (leaf 100617059377319))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127004935774343) (leaf 100617059360903)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)) (.fork (leaf 4407719) (leaf 4456871))) (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 128105521160357) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 92, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181))))) (.fork (.fork (.fork (leaf 95119232573485) (leaf 97318390243373)) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130303738880045)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4489645) (leaf 4555181))) (.fork (.fork (leaf 4571565) (leaf 105015105904807)) (.fork (leaf 96218744414351) (.fork (leaf 105015105872015) (leaf 105015105871919))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 133602945163315) (.fork (leaf 1074605100974805312646807699506) (leaf 4407731))))) (.fork (.fork (.fork (leaf 99517816021045) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 105015642841143)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (leaf 4407735))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 106115288719529) (.fork (leaf 106115288703145) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 1089462195056333739223231430712) (leaf 4473273)) (.fork (leaf 102816351084699) (leaf 106115557187757))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 106115691405495)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 106115691307167))) (.fork (.fork (leaf 105015642808479) (leaf 1104319288879598739917588643902)) (.fork (leaf 4522431) (.fork (leaf 106115691389089) (leaf 141300197695649))))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 117111747322053) (leaf 112713432342661)) (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 114912724066501) (leaf 119311307448517)) (.fork (leaf 121510330736837) (leaf 4587973))) (.fork (.fork (leaf 118211393167559) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 119311441666247) (leaf 4407751)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 119311039013061))) (.fork (.fork (leaf 128107132035269) (leaf 114912455598217)) (.fork (leaf 119310502109321) (.fork (leaf 119311039013001) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 120410416455883)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 4407755)) (.fork (leaf 4489675) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4489677)) (.fork (leaf 4506061) (leaf 4538829))) (.fork (.fork (leaf 4587981) (leaf 113813078204559)) (.fork (leaf 122609439694991) (.fork (leaf 114912858317001) (leaf 114912858316945)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 132505178546321) (leaf 133605092925651))) (.fork (.fork (leaf 117112149942421) (leaf 119311307415701)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1163737993836125587323841855574) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 136903762026697) (.fork (leaf 1168690358751333830316596068440) (leaf 4473305)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538841) (leaf 121510733373595)) (.fork (leaf 138003407790235) (leaf 139103053766861))) (.fork (.fork (leaf 139103053717709) (leaf 139103053652125)) (.fork (leaf 4563499) (.fork (leaf 127008828317795) (leaf 127008828055651))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 135805190037703)) (.fork (leaf 127008828350631) (.fork (leaf 128108608430249) (leaf 128108474212521)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (leaf 139104127639725))) (.fork (.fork (leaf 130307900154029) (leaf 139104396091565)) (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 4530727))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104664576181)) (.fork (leaf 134706483601589) (leaf 139104933028053))) (.fork (.fork (leaf 139104664330421) (leaf 4497955)) (.fork (leaf 139105067229403) (.fork (leaf 139105067163771) (leaf 139105066770555)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224768245) (leaf 1257824460501553204927940493436)) (.fork (leaf 4465183) (leaf 4432411))) (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 1267728283084220674327277469824) (.fork (leaf 4424193) (leaf 4588033))))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1400875))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1925227))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 137998441078801) (leaf 99517546799151)) (.fork (leaf 100617058443311) (.fork (leaf 100617461096501) (leaf 138000991215671)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 26 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 11678081070))) (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 12885426187) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 9866182672))) (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 109960827043856) (leaf 138548129792016))) (.fork (.fork (leaf 10201751576) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13691412556)) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 16912638076) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩,⟨(jointC h 11 0 16 1 (by decide)),⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 105563317338136)) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 138548666662936))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 12885426211))) (.fork (.fork (leaf 12886237248) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 16912449571)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩,⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩,⟨(jointC h 11 0 41 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (.fork (leaf 116559910174766) (leaf 138550143057966)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 109963377180726)) (.fork (leaf 116560447045686) (leaf 138550679928886))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 138551351017536)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 16912449603) (leaf 16913031292))) (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 138551887888456) (.fork (leaf 138552693194836) (leaf 138552827412566))))) (.fork (.fork (.fork (leaf 2236427) (leaf 2301963)) (.fork (leaf 2629643) (leaf 2629771))) (.fork (.fork (leaf 2744331) (leaf 2891787)) (.fork (leaf 3022859) (.fork (leaf 3088395) (leaf 3137547)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩,⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 38 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481739) (leaf 3580043))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3743883) (.fork (leaf 3776523) (leaf 3776651))))) (.fork (.fork (.fork (leaf 18858770448) (leaf 20335165456)) (.fork (leaf 21543125008) (leaf 22482649104))) (.fork (.fork (leaf 23690608656) (leaf 24764350480)) (.fork (leaf 25301221392) (.fork (leaf 25703874576) (leaf 28522446864)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 1 35 1 (by decide)),⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 30938365968) (leaf 2236563))) (.fork (.fork (leaf 2302099) (leaf 2482323)) (.fork (leaf 2531475) (.fork (leaf 2629779) (leaf 2728083))))) (.fork (.fork (.fork (leaf 2891923) (leaf 3022995)) (.fork (leaf 3088531) (.fork (leaf 3121299) (leaf 3137683)))) (.fork (.fork (leaf 3285139) (leaf 3481747)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3743891) (leaf 3776659)) (.fork (leaf 3842195) (leaf 3858579))) (.fork (.fork (leaf 4169875) (leaf 18321965080)) (.fork (leaf 20335231000) (.fork (leaf 20737884184) (leaf 20872101912))))) (.fork (.fork (.fork (leaf 21543190552) (leaf 22348496920)) (.fork (leaf 22482714648) (leaf 23690674200))) (.fork (.fork (leaf 24764416024) (leaf 25301286936)) (.fork (leaf 25703940120) (.fork (leaf 26911899672) (leaf 28522512408)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 35 1 (by decide)),(endpointC h 8 1 37 1 (by decide))⟩,⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩,⟨(endpointC h 11 0 22 0 (by decide)),⟨(endpointC h 11 0 25 0 (by decide)),(endpointC h 11 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 37 0 (by decide))⟩,⟨(endpointC h 11 0 38 0 (by decide)),(endpointC h 11 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩,⟨(endpointC h 11 0 62 0 (by decide)),⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28790947864) (leaf 28925165592)) (.fork (leaf 29327818776) (leaf 30133125144))) (.fork (.fork (leaf 30669996056) (leaf 30938431512)) (.fork (leaf 31475302424) (.fork (leaf 34159656984) (leaf 2236451))))) (.fork (.fork (.fork (leaf 2301987) (leaf 2531363)) (.fork (leaf 2547747) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2891811)) (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3285027)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 21 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩,⟨(endpointC h 11 0 25 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩,⟨(endpointC h 11 0 41 1 (by decide)),⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩,⟨(endpointC h 16 0 26 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285155) (leaf 3481635)) (.fork (leaf 3481763) (leaf 3580067))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 25704120366) (leaf 26912079918))) (.fork (.fork (leaf 28522692654) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 21543419956) (leaf 22348726324)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 62 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 25301516340) (leaf 25704169524))) (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 30133354548) (.fork (leaf 30938660916) (leaf 21543436342))))) (.fork (.fork (.fork (leaf 23690919990) (leaf 24764661814)) (.fork (leaf 26912145462) (.fork (leaf 30133370934) (leaf 30938677302)))) (.fork (.fork (leaf 18859163712) (leaf 21543518272)) (.fork (leaf 22483042368) (.fork (leaf 23691001920) (leaf 24764743744)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 38 0 (by decide)),⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301614656) (leaf 25704267840)) (.fork (leaf 26912227392) (leaf 28522840128))) (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 30938759232) (.fork (leaf 2236483) (leaf 2302019))))) (.fork (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2744387))) (.fork (.fork (leaf 2891843) (leaf 3022915)) (.fork (leaf 3088451) (.fork (leaf 3285187) (leaf 3481795)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 62 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 37 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3743939))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 18322358344) (.fork (leaf 18859229256) (leaf 20335624264))))) (.fork (.fork (.fork (leaf 20738277448) (leaf 20872495176)) (.fork (leaf 21543583816) (leaf 22885761096))) (.fork (.fork (leaf 23691067464) (leaf 24764809288)) (.fork (leaf 25301680200) (.fork (leaf 25704333384) (leaf 26912292936)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩,⟨(endpointC h 35 0 59 0 (by decide)),⟨(endpointC h 35 0 62 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27717599304) (leaf 28522905672)) (.fork (leaf 28791341128) (leaf 28925558856))) (.fork (.fork (leaf 29328212040) (leaf 30133518408)) (.fork (leaf 30938824776) (.fork (leaf 31609913416) (leaf 23691100236))))) (.fork (.fork (.fork (leaf 24764842060) (leaf 21543682132)) (.fork (leaf 23691165780) (leaf 24764907604))) (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 21543698518)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 13 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩,⟨(endpointC h 35 0 21 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 37 1 (by decide)),⟨(endpointC h 35 0 42 1 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28523020374) (leaf 18322784380)) (.fork (leaf 18859655292) (leaf 20336050300))) (.fork (.fork (leaf 20738703484) (leaf 21544009852)) (.fork (leaf 22483533948) (.fork (leaf 23020404860) (leaf 23691493500))))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 25704759420) (.fork (leaf 26107412604) (leaf 26912718972)))) (.fork (.fork (leaf 28523331708) (leaf 28925984892)) (.fork (leaf 30133944444) (.fork (leaf 30670815356) (leaf 30939250812)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩,⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),⟨(endpointC h 61 0 42 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 62 0 (by decide)),⟨(endpointC h 61 0 1 1 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 31 1 (by decide)),⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360486915)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4342021)))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 13745036271623) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 653673446877058986332691415044) (leaf 653673446877058981934644903940)) (.fork (leaf 4227337) (leaf 14844413698051))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43433863553039))) (.fork (.fork (leaf 43433863536647) (leaf 668530539777937239348428750854)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4309263)) (.fork (leaf 4342031) (leaf 4374799))) (.fork (.fork (leaf 44532435656719) (leaf 79716807745551)) (.fork (leaf 79720028971023) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4374801) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 31339638366229)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854))) (.fork (.fork (leaf 688339999733882083300511727622) (leaf 31339772583959)) (.fork (leaf 48934106112023) (.fork (leaf 4260119) (leaf 4325655))))) (.fork (.fork (.fork (leaf 4374807) (leaf 18143619768341)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232)))))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 51129505521691) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 18144022454287)) (.fork (leaf 34636831121435) (leaf 52231030431771))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53328528777233) (leaf 53330676293661))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 713101822022495500225963294736)))))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 54428443107331)) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (.fork (leaf 30239724199943) (leaf 727958917284696616160911966214)) (.fork (leaf 727958917284660587363893002246) (.fork (leaf 34638307647527) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4309287) (leaf 4358439)) (.fork (leaf 4374823) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 96210421866511)) (.fork (leaf 61027123585039) (leaf 96211495673871))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))))) (.fork (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (leaf 4358447))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 98410250559539))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4210995) (.fork (leaf 99513654485043) (leaf 99513654485013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 66528305684533) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 65424633258007) (leaf 100613300346919))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151)))))) (.fork (.fork (.fork (.fork (leaf 66528439902263) (leaf 4210999)) (.fork (leaf 4358455) (leaf 4374839))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (leaf 34638576050203))) (.fork (.fork (leaf 67624193450011) (leaf 35738222026797)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 35738356244535)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 34638576148527) (leaf 69823216705591))))) (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412128261)) (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868))) (.fork (.fork (leaf 51132995575877) (leaf 4243781)) (.fork (leaf 4309317) (.fork (leaf 4342085) (leaf 4391237))))))) (.fork (.fork (.fork (.fork (.fork (leaf 807196751205662003570263212038) (leaf 52232641437767)) (.fork (leaf 4211015) (leaf 4342087))) (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 817101480593356629586108497930) (.fork (leaf 44535523156043) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4342091) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4243789)))))) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 61029271330891) (leaf 52232104534031))) (.fork (.fork (leaf 61029271330831) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))))) (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4342095) (leaf 4391247)) (.fork (leaf 53331750412365) (.fork (leaf 62127843434573) (leaf 62128917192783)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 62128917192781) (leaf 53331750395921))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192721)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 4211027) (leaf 4391251))))) (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 53332555800661) (leaf 4342101))) (.fork (.fork (leaf 4391253) (leaf 846815668756404478836625424406)) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 53332287348761)))))) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769369) (leaf 52233044189211)) (.fork (leaf 51133398278171) (.fork (leaf 67626206978075) (leaf 52232909840411))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 53332555817045) (leaf 53332555817037))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 861672762837914890463374573596) (leaf 4227421)) (.fork (leaf 4243805) (leaf 53332690034767))) (.fork (.fork (leaf 69825498701915) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 53332689936415))))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 70927023611999)) (.fork (leaf 53332690018337) (leaf 53332689952801))) (.fork (.fork (leaf 53332555800609) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))))) (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 64328477483107) (leaf 881482221023039860632889884708)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 65427854876711)) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 70926621089897) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 62129722712109) (leaf 59930564993069))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792233005))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929871)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897103)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (.fork (leaf 69826438324303) (leaf 69826438324271)) (.fork (leaf 69826438094895) (.fork (leaf 70927023743087) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 62129856913457) (leaf 62129722695761)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 64329148555315))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 65428660183123)) (.fork (leaf 63228563054643) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 921101138278638931019851006004) (leaf 4243829))) (.fork (.fork (leaf 4276597) (leaf 69827109511283)) (.fork (leaf 66528440377399) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975260727) (leaf 69826975031351)))) (.fork (.fork (leaf 70927023808631) (leaf 66528440295481)) (.fork (leaf 66528306077785) (.fork (leaf 66528306077753) (leaf 66527500640313))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (leaf 69827377979507))) (.fork (.fork (leaf 69827377979499) (leaf 137997233135739)) (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630683)))))) (.fork (.fork (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4358525) (leaf 4391293))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243532351)) (.fork (leaf 69826975096895) (leaf 69826438225983))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (.fork (leaf 4260223) (leaf 4292991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358527) (leaf 4391295)) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889525345) (leaf 70926889394241)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785)))))) (.fork (.fork (.fork (.fork (leaf 70926084087873) (leaf 107211310260227)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (.fork (leaf 4473221) (leaf 4538757)) (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 91818415939715)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4505991) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 110512261111941))) (.fork (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)) (.fork (leaf 114912455172233) (.fork (leaf 128106594902153) (leaf 4456841)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 88520417992845) (leaf 88520417992841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114909770817679) (leaf 114910844559503)) (.fork (leaf 114909770817677) (leaf 88520417943569))) (.fork (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 99516339626117) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452539333066965942292) (leaf 1000319631452557349114944307220))))) (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 1005271995260933923337441165334) (.fork (leaf 4407703) (leaf 87421711769627))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102814874558491) (leaf 120407060602907)) (.fork (leaf 1015176725534081272640691126410) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 88521223397525)) (.fork (leaf 103914654638235) (.fork (leaf 121506840682651) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4522397)) (.fork (leaf 88521357615247) (leaf 87421577519247))) (.fork (.fork (leaf 105014032031887) (leaf 106113677910161)) (.fork (leaf 106113677893777) (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936)))))) (.fork (.fork (.fork (.fork (leaf 1030033819615609698666218192928) (leaf 4489633)) (.fork (leaf 4538785) (leaf 4571553))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (leaf 100617059377319))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127004935774343) (leaf 100617059360903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)) (.fork (leaf 4407719) (leaf 4456871))) (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 128105521160357) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))) (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181))))) (.fork (.fork (.fork (leaf 95119232573485) (leaf 97318390243373)) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130303738880045)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4489645) (leaf 4555181))) (.fork (.fork (leaf 4571565) (leaf 105015105904807)) (.fork (leaf 96218744414351) (.fork (leaf 105015105872015) (leaf 105015105871919))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737)))))) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 133602945163315) (.fork (leaf 1074605100974805312646807699506) (leaf 4407731))))) (.fork (.fork (.fork (leaf 99517816021045) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 105015642841143))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (leaf 4407735))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 106115288719529) (.fork (leaf 106115288703145) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 1089462195056333739223231430712) (leaf 4473273)) (.fork (leaf 102816351084699) (leaf 106115557187757))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 106115691405495)))))) (.fork (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 106115691307167))) (.fork (.fork (leaf 105015642808479) (leaf 1104319288879598739917588643902)) (.fork (leaf 4522431) (.fork (leaf 106115691389089) (leaf 141300197695649))))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 117111747322053) (leaf 112713432342661)) (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 114912724066501) (leaf 119311307448517)) (.fork (leaf 121510330736837) (leaf 4587973))) (.fork (.fork (leaf 118211393167559) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 119311441666247) (leaf 4407751)))))) (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 119311039013061))) (.fork (.fork (leaf 128107132035269) (leaf 114912455598217)) (.fork (leaf 119310502109321) (.fork (leaf 119311039013001) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 120410416455883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 4407755)) (.fork (leaf 4489675) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4489677)) (.fork (leaf 4506061) (leaf 4538829))) (.fork (.fork (leaf 4587981) (leaf 113813078204559)) (.fork (leaf 122609439694991) (.fork (leaf 114912858317001) (leaf 114912858316945)))))) (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 132505178546321) (leaf 133605092925651))) (.fork (.fork (leaf 117112149942421) (leaf 119311307415701)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1163737993836125587323841855574) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 136903762026697) (.fork (leaf 1168690358751333830316596068440) (leaf 4473305)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538841) (leaf 121510733373595)) (.fork (leaf 138003407790235) (leaf 139103053766861))) (.fork (.fork (leaf 139103053717709) (leaf 139103053652125)) (.fork (leaf 4563499) (.fork (leaf 127008828317795) (leaf 127008828055651))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 135805190037703)) (.fork (leaf 127008828350631) (.fork (leaf 128108608430249) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (leaf 139104127639725))) (.fork (.fork (leaf 130307900154029) (leaf 139104396091565)) (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 4530727))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104664576181)) (.fork (leaf 134706483601589) (leaf 139104933028053))) (.fork (.fork (leaf 139104664330421) (leaf 4497955)) (.fork (leaf 139105067229403) (.fork (leaf 139105067163771) (leaf 139105066770555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768245) (leaf 1257824460501553204927940493436)) (.fork (leaf 4465183) (leaf 4432411))) (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 1267728283084220674327277469824) (.fork (leaf 4424193) (leaf 4588033))))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1400875))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1925227))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 137998441078801) (leaf 99517546799151)) (.fork (leaf 100617058443311) (.fork (leaf 100617461096501) (leaf 138000991215671)))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 11678081070))) (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 12885426187) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 9866182672))) (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 109960827043856) (leaf 138548129792016))) (.fork (.fork (leaf 10201751576) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13691412556)) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 16912638076) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 105563317338136)) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 138548666662936))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 12885426211))) (.fork (.fork (leaf 12886237248) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 16912449571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (.fork (leaf 116559910174766) (leaf 138550143057966)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 109963377180726)) (.fork (leaf 116560447045686) (leaf 138550679928886))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 138551351017536)))))) (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 16912449603) (leaf 16913031292))) (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 138551887888456) (.fork (leaf 138552693194836) (leaf 138552827412566))))) (.fork (.fork (.fork (leaf 2236427) (leaf 2301963)) (.fork (leaf 2629643) (leaf 2629771))) (.fork (.fork (leaf 2744331) (leaf 2891787)) (.fork (leaf 3022859) (.fork (leaf 3088395) (leaf 3137547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481739) (leaf 3580043))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3743883) (.fork (leaf 3776523) (leaf 3776651))))) (.fork (.fork (.fork (leaf 18858770448) (leaf 20335165456)) (.fork (leaf 21543125008) (leaf 22482649104))) (.fork (.fork (leaf 23690608656) (leaf 24764350480)) (.fork (leaf 25301221392) (.fork (leaf 25703874576) (leaf 28522446864)))))) (.fork (.fork (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 30938365968) (leaf 2236563))) (.fork (.fork (leaf 2302099) (leaf 2482323)) (.fork (leaf 2531475) (.fork (leaf 2629779) (leaf 2728083))))) (.fork (.fork (.fork (leaf 2891923) (leaf 3022995)) (.fork (leaf 3088531) (.fork (leaf 3121299) (leaf 3137683)))) (.fork (.fork (leaf 3285139) (leaf 3481747)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3743891) (leaf 3776659)) (.fork (leaf 3842195) (leaf 3858579))) (.fork (.fork (leaf 4169875) (leaf 18321965080)) (.fork (leaf 20335231000) (.fork (leaf 20737884184) (leaf 20872101912))))) (.fork (.fork (.fork (leaf 21543190552) (leaf 22348496920)) (.fork (leaf 22482714648) (leaf 23690674200))) (.fork (.fork (leaf 24764416024) (leaf 25301286936)) (.fork (leaf 25703940120) (.fork (leaf 26911899672) (leaf 28522512408)))))) (.fork (.fork (.fork (.fork (leaf 28790947864) (leaf 28925165592)) (.fork (leaf 29327818776) (leaf 30133125144))) (.fork (.fork (leaf 30669996056) (leaf 30938431512)) (.fork (leaf 31475302424) (.fork (leaf 34159656984) (leaf 2236451))))) (.fork (.fork (.fork (leaf 2301987) (leaf 2531363)) (.fork (leaf 2547747) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2891811)) (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3285027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3285155) (leaf 3481635)) (.fork (leaf 3481763) (leaf 3580067))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 25704120366) (leaf 26912079918))) (.fork (.fork (leaf 28522692654) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 21543419956) (leaf 22348726324)))))) (.fork (.fork (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 25301516340) (leaf 25704169524))) (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 30133354548) (.fork (leaf 30938660916) (leaf 21543436342))))) (.fork (.fork (.fork (leaf 23690919990) (leaf 24764661814)) (.fork (leaf 26912145462) (.fork (leaf 30133370934) (leaf 30938677302)))) (.fork (.fork (leaf 18859163712) (leaf 21543518272)) (.fork (leaf 22483042368) (.fork (leaf 23691001920) (leaf 24764743744)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25301614656) (leaf 25704267840)) (.fork (leaf 26912227392) (leaf 28522840128))) (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 30938759232) (.fork (leaf 2236483) (leaf 2302019))))) (.fork (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2744387))) (.fork (.fork (leaf 2891843) (leaf 3022915)) (.fork (leaf 3088451) (.fork (leaf 3285187) (leaf 3481795)))))) (.fork (.fork (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3743939))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 18322358344) (.fork (leaf 18859229256) (leaf 20335624264))))) (.fork (.fork (.fork (leaf 20738277448) (leaf 20872495176)) (.fork (leaf 21543583816) (leaf 22885761096))) (.fork (.fork (leaf 23691067464) (leaf 24764809288)) (.fork (leaf 25301680200) (.fork (leaf 25704333384) (leaf 26912292936))))))) (.fork (.fork (.fork (.fork (.fork (leaf 27717599304) (leaf 28522905672)) (.fork (leaf 28791341128) (leaf 28925558856))) (.fork (.fork (leaf 29328212040) (leaf 30133518408)) (.fork (leaf 30938824776) (.fork (leaf 31609913416) (leaf 23691100236))))) (.fork (.fork (.fork (leaf 24764842060) (leaf 21543682132)) (.fork (leaf 23691165780) (leaf 24764907604))) (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 21543698518)))))) (.fork (.fork (.fork (.fork (leaf 28523020374) (leaf 18322784380)) (.fork (leaf 18859655292) (leaf 20336050300))) (.fork (.fork (leaf 20738703484) (leaf 21544009852)) (.fork (leaf 22483533948) (.fork (leaf 23020404860) (leaf 23691493500))))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 25704759420) (.fork (leaf 26107412604) (leaf 26912718972)))) (.fork (.fork (leaf 28523331708) (leaf 28925984892)) (.fork (leaf 30133944444) (.fork (leaf 30670815356) (leaf 30939250812))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159004980933183323050757386932224,1862084285640941804983915515923,29856945013238511299420266272559124,2436488464164506157716462047256,2416720113589386319141960028187,244597423605448176702958263867608043549,244597423605448176703030374238472605726,297767842154853557047076814216054706327,1911588589766211018007340781726,3644649027684030516660369002655,305741587804228498985678562294759821472,186104251986539797038821883895200616609,43974660955555465882030788471492778,204715715923834479875035254791665914029,180786690887054981592196098807461843118,22717804197570936019325552790081715,2795589178279578608743152335584827031729545696354209435831,43567507215594198805125342282715322,42512821916204311943080085215842491,180786690887057399296261342489443832002,252573765106100831984798803976665862341,2341300876828104719811335405163223560130816,4536095224758256227553485590822,29856974738307891843248747082846506,249914984625687904231195323970551976235,3019831643854614188806631044571834477835618056660431758355254436172077,20528264761449158454122476777115986,28051717011332796206695218492218493578133751490663755627775404653168300499,27388731423624575929078867767979220540234953880532176951100134157263999460,244597423605431251298329449129104019941,67812783332356132944399125090140824886385221701929721514427895545196610938254732656449511728176435711]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 33789642120216821657402615208607776491565029787602378999390490246081924933266515189522410415369353893589216211691564905514344712844700601060932690722228009150463595041081092700945349596418501954126734394302671732676468801356780198187865665164960192795691872525103808723773649908536043336770124151944710422629608905685996739926086255286798885032412283939069585506161541755162119796092287783721658586080024525289451008929530987288984001496918078723635979139614661031604626408122446365419493557338923052216545932237514655700243329899977948027170876669103373254316430536697029141179719842591139338313595763949462399614032769966450502913988676644098199857979803816486354891638482009877963888303871714559053043989619949377224297209742775544820165483676788452486221140479212466633676108916239225703022392359715563871566294220520286030168832340132845902479051953597219225360408081682390160847251675966051656466324691398097673767982140754812018198268233005980133814970086854713572297187583928590981815064919721372520266370055712357632430799330264454802591637387139856186525450505140267677854650327401199445380630495507894664266057508522522873726353149795108654309955020817451367531922572049240665213936364799487368317924794278358655812600516035198259918572612672356845440580755746552722953338654346829906756155201208425129696727009313973591799917700667666745406673752366257638346698990133137502432901075466370893068990444855553069097347499676217271643411709761590401888478034645937941718278854668504570668718255049442516940594727953316365495834976047965431609588480648123668474531351937793901837906472788703699253021447254458998843555390607056480865841386291935118534673299484986528802814680655922762565148244662562117685519783105979918525607346390271430445596584747961362159866132424935210457542903472425656137237853290694080118234278492878703976296137557769523524041325537003414552362816357459717917108111503149153019586109450338051624941360488298653185025283289736987459462500775791812993763419077306090925070324276743296541043761008048667042269899087857620339464445555460743717125033586628274950888072804297226535516164539028856468387999747629566578827854993040167219706168578860593990119030478729341749959290462279151636070386178946788993185702386448621467548606702381327369634107035512319331725256013739109073430454516799523721990182875625544807325852606647650962995610988037516846690990742500976483766045918857184198784848880042312087917224485608859325407639931532966199615941339631134583934327384681439244000826305378808091144824258619615242137574381080348781734968226251252461956091331905183383301796194388143461263215207367968864747387267766709645429746299512928912809914509814602731484105453129031720051910717978033816667175060568341340683645816415217875346413730042810571619975235433730106335594132693352670267188529168424977527763663980773346262946384096332093067636995118823776858036698168971244361030252812336791201783738152195783793486092683810453522792344777003860930727494)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [233962301564917945434038904101108486806,204715716399240931661029344854877541016,13738239170499473369203402596375472641592136345,43567269502090665129625028923593371,206045106198743160584691743550461383325,244597423595527730689204753130610758303,180786691055414826934773596026428461728,180786691055414826935007800800579949218,180786691055417244786286724495748371108,142012027557,281811994949073091083036218040371122854,34400878286054996355003299541553833,140940972714,145237709483,3644650234838908657026756776620,281815159004971260743622292214492959406,3644650234838908665822849798831,24989711405599679413259709092336306,233962301564954217193286210091148645044,42269670743487100654289191162679990,29856974738307892383682901658997431,139865002688,149533528769,22636298247152283683908251917816516,170159033773666788687159109982517727944,3347527697054309484932488565449,146311647946,281811264772426257750606996552715342540,139864216269,142013272782,3644632100508856551023087981265,142011241170,15578396065443909484708332898620116,3288099320137791868688260272853,3288099321908733349556975440598,3723878398533872701730916635353,30506011848043778176203174583112411,2991094064391856910206391096029,232140323415797669238149855,233962301564917945434128989302559871712,212692057929625910616795628322530792162,3169281252668872079474821173990,25962752021863400093065534578922219,212692057335377215059369014069516309229,265862232723678548598829126245079847667,34401264525765547754731697400451834,26936109646286007343011323707790077,220668399459944399538034935507264639744,186104252075671479867369263687937561345,43162096766047774152942870219264770,186104251986539797038821883895201075971,751328401830199965595201289394025873053751355124290311,244597423605431251298635693903765213960,2341300877964058310528334680080217579885321,43242750948432238402841872903017227,253903155380969617994779996593158066959,29858083935000943687662457752916777,30830530399284353119650688324735786,24528077283212040648022574009561337885197591304004075043824231014636875090166352057133,24649494088976369476471740113958141858949574630272553826421879416723644556347016155950,215853706329769979225705634762362801006263627737104848258195349707859484785547841943900975,24892327700505027497349105012715303652316188209568974527832423337131894051101035729712,24528077283208506859526619276346796354616936593848893036177721261046974076371744723762,23435326031333080248316104245250485545167399162822970770771390934496481434058716615475,1742373338559495512965968680212616543474485,29856964834787577866453521574302519,297767842154862020708585894520412967737,29856945013238511299349896722158394,212690516010896621932307325074059301693,25962722349988821341376621411570496,244597423605431250413191978365706736451,1644360053834124907879560590187592115753796,265862395022569459364472591800288678725,25962752089563983969351706162402120,25962752089568706389893164498195274,2341300878207387803441047987334787848639312,2911758289621937579575088452433,25962682735907564155164629111149395,180786691213871151963536491380830638934,25962603507745050016945417319125848,244597424051106590845695162835050861402,34887794776707811614253449079100252,244597423595537402833829644264231375709,244597423605431251003163465779297948511,25962752089563983807211123655054177,281815158995077412869076037362729096034,122047429718497046194311240301905140033911867413351,3961659608259324773984574608234,253903155380969617994779996591278756715,42594189297145527381072347183256429,281815565128544398711162796566763541359,35374632025900666463176820036080497,2994150058985844805666818116398536251950780379378403908460771242663283714493256562,244591987919657472650655796081387279219,2504646385162247045344412018594736892187510,2994150058985844794147482427368891961623342581894598145016048889033595860446090103,249914984625687903935524994637622907769,244587769029903480873579303445681705852,8965841583733046445585377934158041169611461507,10348640242513888695765120031128780664122119044,1916619174338915858696245878534242788873094,244588337076025290608459886472533021576,22068687921332918247504166001185673,38674336550755930635079046965933418663689406768895527156735069021483210290843633045486999013195897105652106722396095177298830,44542568424457712653901311507501968,200727545010123037155373195676716569489,206045106198739534249954757431967028115,2753282619418823563321563878292,1660153717589941881812979565310636661956065173125544509168806544631148525782537128,23447356888771741744569669006988205,41945152189828673927506035142103982,15416493383062681441518940687438768,220668399459952862018772237913366631346,220668399459952862018772224714126824372,4555904682500627811459051951029,16308731200046001103648469665190839,2693952182760441666778899551162,3268289863133308068728265839547,30506011848044368562085525836174268,34400779250852148744550678072136638,46605911636671183212141038078363223858374403554155566807323595,200727545010068633427437175704557556685,209169109764028522096759758,33330795701107887703312113333132784975877158999244806457147810396604025136822747403216,170155869668251019964563625116552664018,233349987411620134988288979,1034925688525993131541900542407220811271306544429013605166267216218934120071700198296552477654,2911758290802529200292499755991,30506011848043777671793419247850456,3941850149484205748954369037273,4476666848432088471460024292314,156866754083247740392089544685880349662,253903155380969617994779963607809233887,24502874109260193320881697697502177,233962301564917944991317048545599984611,383596636611173383998826793507295154312547094041644529212967172796942228329452,2804150425213817126394416826579396235262342297482893113823149714838522,7806202833410427667229274312619432106156364798,24502874146735860711267074377716735]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 38725274150038659116445336808754185097965039106092229069206148626472007772614963069077566175300697670851771546713378112375604197007184541023215628590726261671530380820765572032520098249828702814987860275169244572624884214111428875151465154695107528172207462915622076839272018853995644074125937491119461846512277266843765454670491860233887094533107909815828977873606859026213337712600850946134318970111883541415215139254327566981729371756354233673391390920997453821557928020167244249827947048596951262352265366189837248221666996374133252617892281151799307730501578515358496101013302172157065010836875998030540389955033195831299278821802698181451858421781768744158850097677350466406616949660171581258631784634161225073055195621055488332349841532300552653356016694336183241401557805906102733840217014543391645684247733077222353044114358926218212005015474658138665413547445685586583134381869315037226045031056670932377667121914586186083122661324757703712811315024303518258777747136099674639778652502188089890361376368565277812555375844428936127604453453680681232967666206220485526439427570184718811762879997105409100454975693227723094730425235248137805753449614724770266284001952485243211058257796804242821656263213633714304197873487761164938983994481434362121003498669258236529395622711232098917027064154168624744804088684270142962831387487999791864595627680155464961087052049333788896809611384031435767831143067460919312279325700774022033416073975521280812874902798443452033589479464229242439109044204407647488369544035236685187704268898005214430408306826351586248807832825718410208961892613217187434926167606155704922097126742828305625411333274269087889473050384852120295361998516506993252198600195107132560182779073398878834871170025721241816129073130977171413278394623272083426875295799951284050932865495959531163030678110096150919314244016714493230277019398870110926408137514958828013595860746114258076367293163034742211338503401488152748909622744591836124211079563028150579937834861581989053343790951607747500133204688800861265877664207824824223781049643459273636488697217245943542603876762978867725659689518037874672637853694655131414475086136560283277025651943832428502367783092873797335359391639456344926182449986691422914901099318125017814470263680113124181761307392876264492687573379627340984130704015032969987622926472284132987517310546546913564867004193648983781272533210276919794873752974462867541546376483857778161775264464312119367946097124206330848439079833801507071972009753136365008803979446106542067062323448844258776429485830047199438835780570223258449220749628869403654601664679998184724711535695020449351670713491647931473360251672360706253542388197618858621137382044522121017676876203339719876618126394639054527871725044108650950448030523357746458142286126631781249292145434293183692077164798630516505216411933954582038774747465948684529171953286541495351377682407238410381044028272597897219928612261753475838644824512838502986783094412050921248530549476778569965622789260934119560743023341768650618129873591683827912120389604871620427270448074114564847880169847026657253255972637128944346522185168855995012791113981052525625202231575247061140501539611374603710850748753464879803216679988679847340670174460907189872276400442599880192171472897549016147707849303498962650220458476418911111260535033841263685994989552290426584196391664998351381533825054436834634523585747333136633125659134688600262156)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1393924860663872436579984627290353708045316,69452887627959578525367759835573865102135009009985589912131858590152253848931889400806712680268370952,1481023850745307100354381416260042962179088,265862475865002157194043504385235358738,289791419692923541869961864077247124504,30506011848043778158188776342066207,206045106109543777467506061348937241633,34401264537855543892709526683784228,42837340469862738669863241236419627,43486615319706200879726026239841326,33270087298228484115689284485891728937211567702981326213230864354130918781048497378355,33512920909756700249554217224244668800541868557862843653387340905348281816699148440628,44461359499843887198057040104985653,45434994447018386152554990564086839,138791064632,138791326777,138791195706,138790016059,138790802492,138791851069,138791982142,138792113215,138792244288,138793686081,41944676733798531495709248820712514,41944914447302065171209562179834947,139867362372,139865527365,139865789510,139866313799,139867100233,42269195287456958222492404841288778,42269433000960491897992718200411211,145238496332,145237447757,145236661326,145236923471,145237840976,145237972049,145238627410,32845128478051455435582247856426905249216557289481771576834857294169299065521445278803,43893452030941640426186517068977236,146310599766,33087962089579671569447180594779845112546858144363289016991333845386662101172096341080,44218049870799285927118155486925913,140937827418,140940842075,42593713841115384949275560861865052,142011307101,142014452831,42918232394773811676058716882441312,42918707850803954107855503203832929,143087670370,143085311075,143085048932,143084983398,143086752871,143086818408,143086949481,143087015018,143087080555,143087277164,43242988661935772078342186262140013,144159052910,144160035951,144159970416,144158790769,144158725234,144158987379,144159511668,144160363637,147385390198,147384996983,147386045560,147386569849,147384341627,147385521276,148457952381,148458738814,148459918463,33573629312636103837177046071485724839207459854126323897304286947821388172473398465665,149531694210,149532218499,149534053508,149533660294,150607008903,150605436040,150606222473,150605960330,34059296535692536104906911548191604565868061563889358777617240050256114243774700590221,43243404621879115461828206064211086,42270086674409139736314939791774863,42270799756893072633023721590887568,44217594224227918884573400583509137,44542112777886345611356556604085394,45191149885203199064922868645237907,45515668438861625791706024665814164,167498630502384936122017563281205630101,44866651141003547727387346268787862,44785739406633699313910045381366935,146231307326078937743885203989286753432,44461379309302662587322272380753049,45110416416619516040888584421905562,44217990394058842542234905365320859,45516064608692549449367529447625884,156865131292377609901809105535169205405,156864157617870763629943435240900662430,25963197756440607443559670334100639,2994150058985844805666818116401530503564159094727059941873075075028915416280077472,3008971446408248227108366713129655988641305496859442605764389577236773017132209313,215853706329772697299112838040409098588624739215777452035967630308726900371617916057293986,26936753373896771997326899487872163,2994150058985413435000808017132177289381950267803819950705288239873898202682102948,37159692081219635016118158491751589,26936753365434291260024493385880742,3644646608061341711345616721063,26936753373896771997313700248065193,32291636424574613711617968346076330,3169281252668908119266956416171,3169281252668872081673844429996,2614616411533125862831633339565,4437086614293784211702045217966,4437010451524426632295009490095,30830500683885788332523516058834096,3723878398533908730527935632561,3723878398533872701730916668594,3723878398533908756916214699187,5070913132336882697309109884084,3723869935610413541557664486581,3763492480381300689683561190582,3723878398533908756920510715063,2614616411532981747643557483704,3644650234838872628229737813177,4417277155518394959670354580666,29856974740725743914825768683082939,3307908778618033211142551573693,3307908780684086572792720856254,4674761435005335321266384278719,2753282622960706511864854680768,216680227991626147811965585191812043969,2852291226636452418628463629506,4357848780225334956892925727939,3446574989898129970780940670148,5031297842006212819711761978565,215350837716757361801984392577199215814,3288099321908733349558586053831,3288099321908679299764377228488,4555885338949590164649665762506,4555904681762703998716461061323,4555904683533645479585176229068,4120135278462438790265752261837,4120135278462438794664872776910,280485769175771770241790212776003835087,3684259480983130226464554357968,4120135278462438794663798772945,4437086614293820249297305212114,4437086614293820249295157204179,3169281252668908119269104424148,3644650234838908665829293298901,3644650234838908665829292250326,3307908780684086572791647114455,3307908780684086572792722691288,4555904683533591429792578016473,4555904683533645479586786841818,4555904683533645479586788676827,4496476307207549781085215986908,28559851264043388645279596993844445,28559851265248772635984480359683294,25962603507745050016945417319617759,3644649025913053013600563107040,29856974723800339592255804840252641,36348613544294680262278551577203938,29856974723799454148540266781775075,3169272794910591342927906903268,29856974740725743464459209144702181,1094463083951787896189621329853276509967590,305742966938750860027394045238614332647,29856964829951874714095794441852136,34401264525766285732600836907078889,29858083935000943687647064321692906,29856964829951874786206165306414315,30506011840789484866328297576568044,233962301555043439782256570371100021997,244597423605431251003163463579737822446,28559851265248772581947881634043119,952905619312796346097323524489676770776304,8478111243388875159464282083399109542146396353429205723178960977105113796258068875439809847825649,8478151993061677343400676597698348528409405292681433095628737040015843202739879407040899602191603,30506011848043777960030392737830132,999812544253998590460794385441513639343217746919920888,154205296027628878716593712164361737465,330781772900989668174221093931376214692644192128411348367604978957,305893210506090148587640104,2896650335649181557428597256690425469670697,281815240302981611722361493741374805290,15603942083970684713948012833180687286057224492995582002936252988826050105108236178882,2896563935180329289225474785376220488996291,26368023871697582285618073192175044,50359886846462587669141394281855235700730625287117207164145443816136447436,2341300877963929563555027906908830953805261,265862476172014914599450145013847561678,281815158995077412869040008558193939928,2372760012947966467867722871265261653860498621157821416885693201257959,220660853759855111717377115745044272616,10348678368097500151653711845549309515910616557,1094464413504470603071743788869746185475572,244588336937369961579110928389862036981,37321971167508361692587715123877366,297762730957926502660739688002582124023,36347989618887365047954577283880441,2236791835717485779062404727516059898324244237338815600101826013341381202884669719405424547322,36347989618887069809970807240136188,10986197219572174988343160836823830387623757445623574697471]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3482186797671722122659425471661769871831014963520796563053537269575587290793095808644441056526092442097623016793130379654314807842477507035743835167139909027833871688689724417507814108830050320835128511070780178070266129791330798501721007528160847144172039025225063177348453610299747344074181024024683213757551451807113226694319571850442790672803808437051757054246124847561801725527982741824277557233026123868898637424841947017573234007250764523391785194827703173193931201637771776392008970474097910106634232430988943150523944156977960744351842556169670543598757588777330973108122730934317495054299613942779497451250301998196022077035874097878537127241877501852167565844507920182530461077806494893558465600047800494502423146066005827658633871620970911731814505129353260181385955922371474905221375978276441061663248025341204829266767558053867603891106730712703136020371620999539639674606411382422023435556118006113460718699153829360843922531672403529353261879376370223547254398775735359869086549596862167341867815046897397409387709701352198204485770263874204640606449716765857216331183097735197368595389866076904024776630836242503268653507407930037148185177140254491316622887753050788019425376615584145951421838661434503958107847871099549024199576300608204283934189516464227224835206920531634940325540150309246207300704012132246861307723320355319053681411137580199903599955507936609685727821961928226539517410844863350702501320217219009633925644748864387586081982120156176107295379967298555686907544001440449485122719636454426032593065434285498137380517703540664947637913278181798347018271055657009377386321051684807423787044504029197200964713469399885192196856521717021643525438236433276250347401337526474108981950427074632660515942501976322503912471241252003182575190833969579812745916894463245583818657771153833350271060464055145898354184456019086253623745421981335229083541706041928051424850448231291651593074122643918213616905667921926784933375927841188780151660417713321625181956747086246204580806814415528085216381883192738194435751130129946893658816589908052003174151112871522172981924203015384768424281883255294271988626018015511991565686733380499724269918617301365085247552747946773572010174201399013874222924023061062078120818877943155398377691967058122326457750174165115755624225358380349917373435703847682678265041661382238592552743352898458701967412371563161990895771820569374571729514983207290348852808966467459906837963731752464460238122136983558805075277104868802144505092242023358543290355660080805710220600375906319713069439993283216822120644947552715287381300993263162323288383615811524843123736999378945448725801246148153666233210029842111707767696424358164747696877299221422200804924407203364735144477977104221566577677261974231128860464460615223139098561607833050214373393930010112800887216973799196601767716545320228230977356173498832606629598618510216402036721497473620736701583520638415041657593230819548546739125662491073660522736805949601039662301853811780563220950745142089813618671750163316800264646393924005379265209633907044034630098110932133196767559326651822229934229805041914356651376487945699046827029677431585496669031596994619620467105351495061307389479700082524398090040127743996056024988488695010958948659625286247806033404401334119828110630015467497121148995755111601167459563956227540399810682938807291567894249878937479957636688543823986222796226506141276093771532910385422090209491594777445727200195705778155307399201227215634241650307169946773138098155637808437687725252259273101429827485453339665088495749005545002851117670017580312482769395662566244972290310772757820942709326512028046286488153273940383587138291346806115210661832425259984520086825425087213908480121569803395952565421186586196797060713723850747385683324432680422)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [163707095676245912167820605346989001079831575926273,36347989610424589072672802137445890,30830976061325863755319075576911364,1263261749083912920786357703147558789715462,32845128478052228714259111829124537821820375183031630497620518079260954097182919890440,27098557114181036642074973939635721,147926982212493825983872419083622946461546662690298878078524766874127813255614038495066769100343875085,29856974740725743986936152702031375,4716002118272668671904525034833649202395989895185951956427413700347626118303782270392346191604909136595228451,7602057936872654852432700430013319804888357645171176871748,10526991761581476664217489740557154472365397878,2548205189829730144593352838758644302124963,316485544778872436819968157445369977114350499375644819080152379869922841528949568644773990620316795601291380462295034,877124640481322821730978355787277227369215994344643243681325062143]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 308210398251668364794396469434650374588657932439238025902833261846587808640461489061808864043015475436169019139736563281059423821473227469590164948807539816223882933448306430777754835248416253626371972046695703106389874869283053999053073877795252664448959735827827360499145836064569071455995877777960237307009644998426464947398685272532767182319776578505690766726191856570298906045301335709157872836115597036640752001585863399249604085570436377579202108599207243937159042782755111166472500967034751833743966099614052787318862056439265943880334451218854631591274017402895624360212898246732104082406481205427715818699673297798003697432797817501642963403014671162811057455569819945210469936087472530582234372621892369889056117017135213793198392930490332777014151082242454574168730271893101668422180839648343077697821204471240585285828855388639166402331847489976416641938155272229513196950532327858408013396450272154569327118128196506540555326325443228793293840188602227445607669583709770838386074517826260691546193299572138502122778267819046115076207253544924892715087354991096056846888631634708368811570316006036387648657886751005538670893029392579255054013395169992517714504344666628633474270495670073223893660759622577398359851556138691419031634883470463887817878326190789779188585540312931272185655090939532517135530928635794793635544367725292339392583209343465506262354183884826953579715823952143637465043072918936438223624452438128257184647097851303795759483182604621643843787062128831241738535554045932274598183972981767305752005895875464375970040954147595321759737253685774713955697017999929307119457018771608465304583886260336988133601100865715064119455975851094469521333727027863266940940455064939409515299897923670163987416293960177646022408225287733478296201709305850719745259862664470449967871613564594439739073333532516362805510453845035963386437530531906490645477044063410293663800856180734988825619970815000272116464966182719831265413962313106468535373751222779749019729991049794470801169417351643259987164842291425504931625683702036931255670625053086743526302320114684180766300063627351898304395773315757681185205993897451032616954910779335271580864877549639934558876065189045159269745175622826975112793550116180473703573142290649932160119736130902720209004742606017866261720791770701529025639094314365971112235809911667108542053809737873718376273725877605239791792362649102005128722992526565483738308781668101194639996357249350246323864690851186549796368284009317325980533805340855406522601834325944253094997342257063806525306650465782737453951359056483022600065766276972575938088216479531155032929972591027512113164763047938723590413441819680907325223535182413562254180982378151308321846895863228063096282547812)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [6039725808041647877339544130109907239223564864956371170596897389025360,157130338340923956260304210153492876997173915687062,1481023850745307100354381416260042961983639,29856974723800339718400574065514649,30506011840787713996911619969030306,233962301564917944548451073376853661859,303082807244587407241764982834264807589,37321812696675042628810070742702247,1768273561342849626586170057979778296848138663217633363303187510201168349601643673146593908914,244591987919657472651178308204752181550,8578357880237797275011917072031154386149764444833838218556072765393528303881688182765623730870607,253903155390880393487528392234463107408,212690516020836410021178806148493482321,4438630951751917823507425995489876860820507529186294634839,353584951541336113086410922290035366233,163707095806914341065460975316924850280854010992989,154205133708928509175290567495198185822,36348613544294680244246560344676703,30506011848043777960030392469330273,6277796213569435513271896613199638080059789367819593193833,233962301564954213651421258353375975787,273045878383482150764453702089362780557158720378273388019366357392299555676384610986760556,36348613544293942338457013966608750,285799435537612702230394078295844395375,233962301564954217193286221088143972721,3644650234838800511252675729780,8478123474556855111993385930364686121017873953397953219282420532265183148532592780364006456301943,372204367015233805325378681560091400569,28559851377683448706725066174372218,32453598578867518377523693843093884,3211666673355196804509224523548354820213676414,34059296535692536104906911548191604568425867862402616483133897870325759309606087301504,233962301564917944548541147580503955842,26286993318060046824709804441835907,265862475865002153651944363268621474180,174443973988401363246565036099699655027577094983116954663274224005,3288099320875715681430851164550,233962301564917944991317059540984764808,32453885830526723783090145503746442,34238985495089327422093531833014668,37159860451945310204367207345002894,23934372461785990591040876000123279,33573629312636103837177046071485724841765266152639581602820944767891033238304785176978,32453905642403350847595833979312532,265862476172013705378482625205320030614,37322139518890485843187749662103961,29856974723799896564089489206974875,1749133610096437824868691901052028479127625206576953405380926498058853339131287979,281815159173344405303593612030386641324,29856974740725743986881163159968175,253903155390880392306648525745857993137,353595011675925481313622101479824366002,47489730822237565450709589855320293242477733425583309436134607643176475065,37321971167507623768772758745553338,2994150058985844794147482549968535230894451250562360317040783578532725635134265787,3644784427818549221708359276988,1644360053834124907877494536832538210933181,127618220568158819197781288272410483135,36348613616830967416983647238527425,46826839702944776074259020208796829101930893521090981702463574285910284741,2236791835717530243224671856935102549582487575322352903929963328318861466928827829340133923270,29856905399157254167244872430819783,212690516020829156466243086382749718984,942002623269499861710005481271835147114961,4929029524829002258176779563990193923827911544556315253203,303082807244587407241764982818158680533,315971629185201609281595092626259094860197477052964867748467055090,20353835774977205545757051597135976531973973910252958338551084332486676102312776434036808416564885161831829971348482466810445401844095487]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 846115423394218038814532726769681494953900138977263926181502583615742317768134603999845032059145354935150695052321757210681333225066349926108241000214069783447603055865782039594731819346367624811424914484835509093297212282379489888888554788465798398849350592462196064096784518665043681352006040951122623810853424696038031162902208557713286988642502101463292346716921559303376904225933628467346338885126288039788201265613678691599062315939740516149165142303942633856734960411175758665109639935007940417233904635765519651466122722877067987951515543090964995142584018122707639187921958320123828761303360263794229708442373308715076089586612385180802747707579211964715666358877552773209652984369334009234176810826599965361437764244772468567459607060719606832435331401139594255264553842230637791944985604563038821687663103682068861921110231640328230845727319108820158198158587236876460033540517591354451248517124799371247100737493083390251208212649582866100516265233093153207888459383310115266134590701504757321695283036421353727454544150270515766410317152326067947281038925541930701281047662435356797871510710052391315826334510689692681772890591037704993930848649660694463378282521919857086107733110607104350862319577112569040199635350281915775694215956273509928838123130538973519354552781790401759938596492192617458060450266829036380939209290127288803877553713108484793368339219074863612359433959551847589131431323275526447715411677996537254318400917009418542523851331594233403482123506062663704804417983526475273842251956524678747639427289627717817865421995652786607061447793328967974299008323152025083270416050637703927394189682404470961055408188583099286358546053134644646115970930995113358537494778933915295686555787056090479017641295823009888779688732072726958735799791807744759134578827664325960079267669669657517479540584500685707904064400517870689054417411411104227076709523618397117221585315172679145200619308907751376987710986734291570838134182584071653834996144274387690291359537610731856956891338655239311752372506321516409197866459609318942887105855587573022327908628439234989641954207726271240715850365417295724874484850852532065326146463008580947445410263834407080650385781506772409510029132453470245284939990551905877065323225308773535591569585539743990209222985564119607531468453098526449154739066104205788520956575700610122806226333945196103142431979663111214383057137467311767475740111294634732512723561145624644504850845912915989596942194225175559256567066285171608820246326421961484809037289308970406173334764459733838762217911350608904674414031508281422840370942771987820151981219443862808194112801027421827414997111989264284226509438775400178688762716775377615680927185571075623002059726610740148770007926895171627564053121034435504275314556363462126769513861993580693744456075472103938378266574127634559885185882597317765709800496217851765204269725400771037755199560026303985240343222146909794061966050658301769991739553380922256240517050534539200846541486052004498473935349757181687600767597145763311168966214357131024062689605716371594512)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [233962301564946960096377471987784620602,233962301564917944548577176378059790907,45191318289781158529746954191280701,4555925234239507208155616025154,36997412993724048717548217946085988,26449272401930183902095359579626226,1034939117892725394408033194046675948279097245404439237483808982427217543803474079666600516340,25962752021863252519134941309999862,212690516020836418285482280756957944567,134470283546630348015702813886870229444198434118395,1677031148742631301095789977472634523884285,29856974723799896564157659196332799,30830530399283615051696364278160129,26449272401930183902095358774319874,99064257285,5358087406120805716087221328646,446096283949101959950211849,353583896776798888393265819896591227659,52093929536524157819663,32846217877169083859591235585271285279278762228824835111577489493413994775727161219856,8478151994554011391978368253567104293431339045016095521346426859934715973804947191237932959931153,28559851264039846780347651235781398,2814875558243352006872210167063627717483287,289791500574969112473386972039515609880,180791640716103037802978328794078911258,3644641772358171363418626857758,29857420391886331842123347839523616,3836087548218650282393803440915119821295819554,285803329829580036330057194135986019108,36347989618887069809970807240137510,121319087369427989526499044688662689905019254315816,150114232937276838333426071343594857863435673736648282013677115698197947181782223941941582145579653932,204715715923878005484186006542571313965,200727545634048443732645679314963471151,204715715884256666982841400419165543217,25962752096817538850997489246411571,42090544034732784271695184523831158357659752407335525855501763822452030629938660902722097158428200286417175288630,281815159094115033863545688613008448312,30506011845625926320801133582129978,34400957516636542958292661924272955,5138005863614841830040916079569233197956512745036074933532930154018710914461818310745431807649007204005157693,2955855452891219284331082890553847976019717798093001937265665827717623956666213812818042851526607061246517407311448188332061568899906,354244615769565360657607717522465987396,2955855452891219284331082890553847976019717798093001937265665827717623956666213812818042851526607061246517407311448188347455268559686,42090544034732784271695184523831158357659752407335525855501763822817406039271386632273018366607307070128177388359,36348613544293647100473243922864969,2308629782974481707271758689410057663421258,134472423808343525672186717381100637300792832269131,3723869935610413561348873788239,254547866806943696446815584331814064129028424493272255408078191603517790802300157290310469646063905888937926239706082260946099029,29856964829951874786206165037914966,353584464694173729691511836379152718680,37322139546697403061859105378802522,353584464743682867896637870471059151707,1377018814961397298710094143140114729438555031939947358,3723878398533908730527935535968,27098388727737259745465289083919202,3644650234838872628229469379428,353584951580955029456525739244800514918,22068856289649154070303106226592618,25962752089563983933305310782462827,206045106198746787804854419809362549615,1644360053834154618443012178489415758814065,42090544034732784271695184523831158357659752407335525855501763822817406039270722018275125908670819137801018252148,200728924837970407902619165202551577461,32453885800303577860326058170489721,350936555684355638941192705867319155579,281815159173344405303521543444453661564,25962742176372263093350481607531389,26936099727048771907200412662766463,29856974740725743986942745207380864,180789044280397931634582743388680100738,24502874167286566609022247913331588,29856964829951874786153388748282757,212690516020836410021178788556307438470,212690516010915964745421141548668558215,22717804256813466701143979221195656,272548555147087742648964871909049673496418771478665992148167817894030952326054039323417482,212690516010925636152086164764332399499,29856826167367962137818615895333773,29856974723800044570455812831878031,212690515951494842859830994535776787344,65541695825872995148515010551483280684466884657139420881735229561090072552994849257742644740347355212356902984594,180786691055417244786286724494137727891,41468604950067456088996,233962301564917944991317048532981881766,455767690506018993347861417,2703702151933648721566110948266,35374384433056663080494796507847595,395349481378726913249344553909763102255211716967420897664628072033427309992878,105262288946663110514090840460802215974750161441340379671894959,48253119771931322661836075887608946395259386229369601048241931464294727952330711269122845609858672468169054067636,3149774626920555121276757622581988429098662311054552240968887096007406058636319670,25962752021862366931282220647488440,29856964820279730161315023364266938,29856964820279139865504664390114235,29856964820280025435358374872521660,244591987909753951450929009756027132861,253903155390880393044860584262595713983,42090544034732784271695184523831158357659752407335525855501763822817673686336028567948738620677150877387642215362,35537218124944732582975341588061125,233962301564917944548451073376585030598,2177924134394696958790757577728824579726280,233962301564954213651421278132237016010,36347989616469661018706706166717387,29857420400348812579478538015906764,30506011848043777960030392468413389,233962301564954213651421278145392122847,22068687851210498055109441380162529,206045106109543777467506034965490146274,348927703786425697165992489281344609259,30506011840789485172573072236780524,5877966123618708124673483716254079953046857996860332274122132233690093,281815159173355286373839906644562287598,2177945402286097666895687446139895498152943,30506011848043777960050183677713392,30506011845625926320820924791430129,3723877189607710771739761482738,30994037522091017587401644041542644,8478221253777206660725733021286023377260470683109040727384214644513030501315965961977225906592757,1034925688890243549739292246508680364031542523611963589255244259900526586457283798271461170166,30505942510102213065038216379014136,204715715923878001794837172006498737145,34400789148326948359692400328973306,904040344814216246511890287541567807235314452946689019,2901971893439053865579837921443282954591228,253903155390880393487528398838243990526,233962301564954213651349200745378913279]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 78929234378208419436286336111648241773611310681466779513404087335613590028533853550226825425941755772315418652302659218016596070102535946083481135146341165139663649138827114730997719990543878853535298007035965182132280222342820504453763613202659099240253541605610499674882210537803387493872570740344484976627065795770981927355322280965185623145283491748946760400269497827258379273134902163208841658351680921963333126041786713633881531591988205614438281753871539206731137647763272386137077562631935011392160465002352856676000544846557532378855472753126813492405634339455606472938816138216756957765739922635587304272156320071933964688204481139377651003151775754535996762769558116850374514898442221235095418932786334481651985543495148758523528730993582695990815843721048292583002646361972661798772539209062498664128713332898922502158195048308940912122236970826075514466340714689043087195164976732401312475758277926897553187542155095844247405044628236649458815358134516099729695839435283088431347793714890977678256216798712850224298314222684833383612134706983752678185646766802619444998245010855445536102481246859102905170936989760970709164401950061813150970059904757090255423193684566766460319457750207934795806278407119234622610107897837408730370566355665530065975010180361677380583010151813568259475704709178079420267971707208101020418519632370935716081059349154171339965594577073236020786314601252268814530232924428364287403872870468025382081549540073803564328033521618907350718033176596129740246145720961685584341250397279554752377424111202248736817269209439265186841338923439004869260113388769494899122244182083102717572059632063088431524296736702134535728455077454325266349588163757182706107136819803945630638504907434036789605401466356647303247483868577850953749103791699844334182641494820064092459955057406794825567973816723386025871610047049193556120446558724759537805129483681731868828304200787027084982938081066889529553666152463427318055083191234120230263148071886448592122571788115670715803390269196594194862707953185457463302800436964820170278484535651885925658542202379550376127252751404232966520466582378635149003464190313589782051844195891333012516913961257717650467496897194862227073533399389098188343594340194944882215575164781745679725526339162752511475021899018243740019398516150146301961123508550122329553873586762040361328302072959645030078694224193100641770859563170477058233031445552724415022908970634506271156546496797095338662136508293869824089979505275577364893951457147267335212710513044579207779809085451740777230548305257146766345807340586786253816320271522985540342904419779392923524737549114610536118222090231604105862695481221650437732012098094814696091670876963789004299556672665488895799861652996408376714288303415189593874868537084317142675952214840609638630105965260298391098095262784356254182606494475072002929884663409471407340118429741058700413960116180283084924535677037059547441168582238940303092703717271066650046735374851918561337228295854379913760080906121168651420122696889955674825240138335185647143150746131674330720422012696027975846348689049165735823085325716888905288712243958591037542395741161167959988578657884106601752824434231496275091637946810773555828595586031179020597293245926549017233620620977053356106301049511831913125965727437)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [80354307758261902962863939418819371527251550994839933578386432,233962301564954217193286192484198161409,36186334458006691509619543880735746,717525161574549329067330228589518008473068374864370425005232397315,200727545010068635050768679594825554948,281812643986184034713948628240204831749,904040344814216246511890287541567807235314452946590729,2308629781919647840565619933301245562067978,154929522061197964722051639129158319831460158381067,1305153123558599692064260925846475610854763935309634572,212690516020814649356425727430185982989,2177923469780758495919401224712934495099921,25962603507745050016945417319390226,30506011840787713996911622384950291,281815158995077412426246040418568641564,265862475835275876673440246468148993054,212690516010925636151978058582066207778,281815159173344404860799685675424422953,1101580558531969597292822901474625625909551850305494058,244591987909763624186083874248580308011,28559851265248772599962280142052397,204715716399240931513455381269547981871,30505942506474107620828778805763122,274537848092726889217518984579119841860720529231209037320051951289824437198006591513959476,180786691055414826935007816193742740533,37321971167507623768772767603924022,200727545178482882498184913062997466167,274537848092726889217586387737600498287172258842101922559125633939716665245465266036677689,26936109651121710621469832621759548,233962301564954213651421278147269631037,36997412994931793837440328041503807,22068687892318255800852101250423872,566442021587270072847397447795489658443832854387813890668579498638632786937907847441387808347223503888711643895536705,57095425069363890417187344412913555579270639580091127578867633221383822404,4536115777825355249546074102853,54455112777958980426822,27422946905149826026989546490666056,37159692092101738334143883918810185,23853123972658047144816119916895306,203386325559850936588295129537867521099,36835133924361464179372770690440268,36672854840491326993900825301064781,3644650234838854561045811731535,25963197755239945819331059543710800,4437010451524300507314308258898,4437086614293658086721343986771,3644650234838854558846250687573,42090544034732784271695184523831158357659752407335525855501763822817406039271386632273018366607307074528908254294,42090544034732784271695184523831158357659752407335525855501763822817406039271386632273018366607271041331158424663,42090544034732784271695184523831158357659752407335525855501763822817406039271386632273012321240303205236902829144,42090544034732784271695184523831158357659752407335525855501763819528715057724478546126256028100306076047197183065,42090544034732784271695184523831158357659752407335525855501763822817406039269392790279340992797951359537756871770,3644649025913052998207131884635,32453915507237153225034192329907293,3644649025913053013605127527518,5476886125610784634690838174815,5159845313771883211573554453601,5467009204911340248280034843746,5397655544949697129464526445667,5556111869978225804651614346340,5516497788721093635854842371173,5159874335076400882013458013286,5437269626206829298261298420839,5278658539781617894542712937576,1034930663397706468747359405953015660819255254518387930969319822519584479930001720048660782186,281815159094115033715935707226313071723,37322139526144040796913117822327916,2693952182761000181303219723373,29856974740725743968868964479966318,29856964829951874786153388479781999,3723874771756197669658719722608,3723877189607836898917606005873,3723877190198438934259764468850,34400957528725801118401359754042483,29856905399157844589160423312759924,3723869935315211555790528486517,29856964820279730161315023095766134,42090544034732784271695184523831158357659752407335525855501763821721279811273210092706889332639480334668561226871,20446610168748161147707222080232568,19983776343617473274591194992452153018038885497,17850501382577995330064111815105658,19983776327666737325172204517606521071232883835,204715715923878000761675388690687990908,22068687872975737888951016173575293,2003795266946496588841817638312256127671422,16414829489969284127477428128339126327112670335,1377018814961397298710094143140111630061243096511913088,16414992826172372935346372078371774988754132097,18057492945861062742171926157655333441585439703044200607204345389688815689461906756775297412242562,1287211731688832716795413882423629771671471279035391108,153389435186653094718261413225702096359227564037109108105181035745887367598562202378274709830011198597,48260434738614125152486926931536037154002809886346147423625465004589063305,46935299440030336905299453805978848267132196963689433205034260353619598474,55635704398676391730315,330041766593454182076882060,26773830569670458128924066040618125,43893452080509369971880380652952718,3644641772358171295239509679247,44461359499843887198057044671306896,126333884515715465293196205497483179540906778613315702615948294324883393378729162848869521,150114232937276838333448330563499337568940301593571076344829072577539462969952617826084317547176664210,360820050377071305521040860003414215306300200406390397977107315126973402564072310415758038721308912974411577073727613857716870291,360820050377071305521040860003414215306300200406390397977107315126973402564072310415758038721308912974411577073727629251416530068,3793058794840331322652333741364092590347355969149950972319814437606609835321952530240284158873753499516587890027758984341,750420791603067333536466870931613977264324207264172722357197544598,212690516010896621932307325074059074711,233962301564937288689874613543615077528,350923899094260177253269396172833103001,3644649025912530536666133601435,388070205934956382462778526,28559851264042208053654481267596449,6459061066425123020744166178529302618131052404763836520609384405264802313311763065499402549226333889097735331,29856905399157844589200000361733287,30506011840789337598651277476895913,269067292492197524032623121340616268635739846380542437408937952701614306724406483899129023,147926982212493825983924302986741767159537368038063002866223306442272253462091654090576849116385778882,264603950226253980648993698057142890031096328786431043516664649019095004652966753393188064,37402674907395443577681513712721137,11304815621806036512889386889467790434747202109825290706171,5279133646005376947520297606404,568964344695332614483096797186880246962442342000251557653944605943454261455611100392601498171838874885385,42090544034732784271695184523831158357659752407335525855501763822817406039269392790279340992797879279952681082124,41945746405877330293529838219369743,6039725808041647877338082271660653159815390915552162525203457360796944,18057492945861062742178259642057567342357327241231397907784474807212646271925230639690655867346193,3495972896744041673226151107858,244591987919674398055284643804702350620,180786691213895330479694563797010488606,1481023850745346749501718801246537436634401,101210692898,126048801236874839348396431445578561569237053632139231708172024100009935732839850013672605109899599145,1878273504368498390911494938838706704865745045159955345630945058179126167243953172122237672756,23059569502703561583224357057891538744301952310,126048801236874839348396431445578561547844690819855719815714524362527559414778660965017754118752673079,53062934981452133112394837872030940949558941275835196291446227241815886604604843438141742713251518675911849385276,1034939117892725394408033194046675948279097245404439237483809793792958973805505884664795077949,82526851560958399316638387819337937401048829285358742554623746922484695075733424562905286056605387912362314702144,289786876145961771415217476801295686977,360820050377071305521040860003414215306300200406390397977107315126973402564072310415758038721308912974405532149481650926190173506,2814896167119304057994264879592596118248771,568963797081644052572146529110279193679074997419430740338641910359461462529509072107674599595531598667080,1032591779732478683944249306064417419575860745556427566767492769242738713897315845145232895680916024827253,244591987919657471765518364900140162423,1379926471086041248031374870498493198106442999881964928,229281433579427256536529340558150983552992580859944362266092986773733014342994100551687569,8458991859568465378867310029523493070579190928574137148942413963161175548894451871843307553658107794114584059,5568652328476254368238579589569218982222889106733175850409829742979319277549127506991285530065352246547043908728145583615]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 162362283230711166694122151341667180077360853413476756662404136775932436957721142810230328022684046380384619589242020766321706993471094035557019087547090912406898704475645021610521330198180557341539545134907565924419218078386176436894081434948318567724658915882118415148494253176148815488285871279554873798756996746832049195178374356480123936037598263077521375723764969495639375676973777901416510305612545078041288122462157276740839241622139643318525075559211426534244297892584517039908167504016727248116383741995062050442503678153648137447614979954947584709027152643596128244664231933558319172066633089326467763183952948236570035070934111019416456151456602915514908952605442384917093788178973023950652823500118366127629261979330137525348720402418404005477983318587818247411392516384203310403889694782556738861624731520655744551418537751794004628993637744456094520935882988263008352707920043224008251100904157172804830563567488786168556163466136816298231523457635051769620574545564211073018868355449142930959248535519960756097281811609524286867650187723218353124291608351554251727994645932711430326885224958845600059838457208439776942964473069571550911139514831763855670732602643961239331780426494092446171141130347860089405660758510103596018353053452745503734786054975725847521685779986590431811350017560483413711335273747628658517222591764213813736704120404503943301540616252313500505642522279556037573104485113996861258423403271894252707593292673138502812714640664661817271939411200798628740388629881680502998520007684305921076840146421420850498294145269424388877197203582125044358780198017445864996675991832745839059233385090307145821376708051108304581885322449143939879693727919327013921642543563395167071909074065423230228431905109271399449401511360046397833720837585607413481685885345010619150795792795465158654284466028713930906479544400777430144103918285096025837668707703956445458547702423387617378629521024772955957791633197787917927228108485494840850101110209803649807594828798047220254328728665008500717930809790427532677380129840878142099741222994240427088985392327273812925774355696312821110002335508063252572206669784073217076139164499514456536283390785642642547299975265563287350320750796221089922811870869587714519936241047070743105040290452399375636513288377157821847090336054724144487040676136839128797278277590548344510486967021790591739994961387072307355128930438336690525649012335087606882369165359870829825858058603660781890340058603780280165739558364329748483322128464418476883589184734767826431743329041829936961748936491421850092091527767829642865488357866557671704622589961498072686064207567587880816209284584561207395245251482593097964519801857039946867949123794704141941717885084098902113713184237470939822491727926576233362455628886819496753224767725928320743464407687242168316253133027099528998918034473998055111737201878717093248959571538951564604564619261924479115423865815868857526408766019003275138268330638627278624863483376667791639729448298709341462043530013333289038308732703275692212790125728997546493444622918910336721343319641411450126922853760512181867090131337518822919719183239868929070075698917182161958763082763424684439798559445705957006541000914801612094980228947446569950802263313117306965850090528447683370851077006299368968270423694737660345841164661010826359982066987383737903482939722974241306334246890706680387095866570251026292406103865289703357055280917656282855708528075075065769150)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [9991675835614252638611677436961386096025935416,69453588510942875082675060126764174607798312026790355549745964226457175282399590267536367100373343871,4035078225666132097441312755158951263701182906884246360355490193560852727420166074779037724626516095773853420670911880832,1878273504368476156112067259330745432314601865607530107790914783533970121837385467720528830086,27988456247486028613679360676699664679150130218745950288647389644773028896876445048465,568963797081644052571903517638481860207214897295454785857049032662769426926184808541528897760581365374610,1595520251339349529329645314714022312812878806357974678,2896563935017990779398043879188531699064471,13045727517036719166927110706241671148081301497456006078104,2824648595312893696030531187664689965186651682577552407005351520145573398722242199045130426860399319484831698751957606041,568964344695332614483096841651042514091861384651509800990101221599128373061587691544313757210480656621210,568964344695332614483096500755511971509017342763296154658253447262991959782043235040734797209328741883547,69453655358321942955905154408599024425411792068201464655831870764319903211995136921322457365288689308,568963797081644050582853405610863507719570583501212219791060589958450762810545170350495875704458697612957,568963797081644050582853583471132625057546004832147379936817307170070592767653164535036611545398096535198,69145754588287343057173501779079603630794642866646383304951000753970826207839250500134039384265653682670625988255,566442021587270072847397496687337029889957644683442705982536288914476971825161949013401376713733655190867792550272672,69453588510942875082675060126764120674740941266941117878476036726737023968248858261322765986363973281,566442021587270072847397496684353090471498924830510412493655363873874234920377862708758592852374698208792592297074338,566442021587270072847397496687337394140374937007643503381643818324271967276444271289561611428560481235421268526866083,69453588551689068443626649575369916586949328582563825075485000206022845257752243563937816307837279908,568963797081644046604024680721042154342627919533604704651575223094596817640617085823614933610180858977957,4035078225666132097439398910774766128267356967435518441660806170308821166538293525498429015752216641841032846641016708774,566442021587270072847397468168833725457569729249403865650349563603714455953336762383595320467222284548707381959302823,69145754592773394393844150319126244896045424922896857532127011640415071973536125077922213767900496653975837318824,566442021623999646874371279417765160708208764912287263926315993091573544644828264899718740691385490220109554388147881,60127351070435823462000471511990920535494819664562035743810526064941389027443968709403819232815968391425033346730,561516770812711803966893885090104369232323220580301123956324671839649230971790747609361746741225175235603539286924971,492563259969010265800908119560980951043263709311968070236708955943696614507536432268946529703229726316805597239025324,2743953286622677802603783713539595844720962051765748012249806234696230718277828510375433992198001720564388183226657644205,566442021623999646874371303862197240972459092457836322237961455118989264087345594809564367658787913424703504565509806,38015338324652964802214218438856431799375222447480917399346223324820697186616817429500920976508785260337329690969472447389359,492563259969010265799873492690322711961585182560656035164002165844609543452822489761439504135656998168020089120595632,566442021587270072847397496687337333431972054953610025629927328840863839616446273008748037430271617459603312423837361,6459061066425123020728748915263235275855347665353160379697774125715636406544253404820571394888890017294425778,561516770812711803966893889158207896481248970962935781439351726533463810794800213937601088422121148787210866458205875,2556573416735570795053284093001680355910068915517137377222136315660772832833632241566082547908534316496682984969726635187127940390580,50910705335781701646861873183141058544701063115850438732774732801116479160,30506011840787713942824443169251001,15386816557235698162646048760446601751445885109845668922816714399722602467624348262331268812873402,102285483707,24989711416489013764852949767593661,75439316670,281815159004974887521045105129060310720,30506001937268728167679700815879873,233962301564937288689946673336139390658,180786691213895330036846605238414876356,1481004571746467187767210688394810408148678,68036131985595438898887,306421453807673960557852042707374186184,25962752089563983915312908680470217,2902234423838251931440130062349815307673293,4437010450491282843585693621966,126052639350814161531884644042710759049065704324993933456736358783201640465642999881666601589493833445,676028851320972059632882143092523565640287627217682032180917791144744038975186953125088440071339067540912889011478246,168453764646711933323742245853856033298271720972014,126052639350814161531884644042710759049063092952580324629600994589952623991688035384900239438928518895,30830500683885788332490530710003440,26936278024267008336379222115622641,229281433638727283881311968243860617738456102029355965749456471311827953807745156712505095,36997412991305459100454209546624777,2278345953210302272962896451668282100461462509109121383847232232663975225696222850626481356450280153942229673568586532983364476047734575182571335660383388559885976652321857660969393948,567690619609394178690232821791202812126862353222913120037460079127072320111130269658404309027986057028274080616390497,11304645003914783169303816111942950229803868954662601236323,69298171339037375328397543348229623974793156351291904250129412249105344088774968927291602469776320308038605053835,354257435985675458959270499547140333454,8459249431034835855517278240750686520360344432374071454643745712543623396349629224795751644437799041876729752,85177524867992925080116921078228803872552133784470001495318428,253903155390880393487528392232583798685,27988456247488678897751564269407694417228461411449349007106579311831331025772729606061,212690516010925636151815924593944469422,12316335193099389919203205057908755367437931699827925487038157484512475762959727523620457252233142,1405533900334294437407002185483332935144598839362080568931872061383345302925262080958255284530409512621950871641712351570472211878802831909691391]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 66488627001917646961730914230132383019892491135550212540786895428808790661261589489590752358412125713161759756245524830049689237696128307472518442401546620640532935789440471888650267627965950885510844856219536402380305614784077759204610369671995598459717778306047776660690734286623992095465006227849657082602796976363327571179729397381867916108108611924748647253046728193983184618826504006873039850896218532297877625268825902761205892642162345469206854401591107466014188249957268619127926977803342351236623915605506510387374709509831003153469435450290217751916851776515059869581499625759239869758392388242561144131104131931267205564097233359341785622952834909620076677532390400494183884235810117308095279768767656860360843026125636422598818426437849219680306237423984251837786340306433209995984849402347230558318498677496430486561948867020255505690442382427275473642891520924934136575790877923582015251859991927594024550625606582412960577873873594084444527052554334053411121574695972872688192098923153128810738363143629104542329495915971049264129349451091890457841145932040403958311204947387371852497138966100063248297075859543776301093422799856021769394122035686525367863362913554598961335227795753638573886366785251977705401721525788255121718202653286259675829934356394012649982647307891487641656594059166678113046497805454905613313566624094437091925711811784703480884589305214001179725203786494859249075627897499000133537644032755535159859440657687452703742236076881109001527314186381753633049591268854314968015014018888002991665087726700925998461981724860653907859411319935644218695133831210618289505845509471831685705119087153730239172493173368980867251760940766995519022005349699674713220772905544509108369655976811947346193607121131725631617848515528925034423450254588215656979339553103987346338221432631171576816614902216195648681807923475129728310337992220288371543601935769970417241324523956857406960412899595438156793853096940186311375079972595208681375760935588920658645886967790133201371499574655903250858212197046669724878548559994686611941287826403753347774542166285853135835153222911695464734410989157796693614078792555999256057410934126291158105152837539004740557905778910136182894667424393943665896724115292605819317012496092390568750590605391201343391067331462028798603893408595787928174275675507609043753096037196479936590234041674476440270212046146939009751149374669475437936545165743579426850940736215509794479892285164765453274242646776740923075332625489833281183748961712263557859370996706002611163699266095815119956446056804423299105923512875939134327921557796344779202280094847124693728948658708324356435434119715951485666662024772881707397508906959715034748973313954932258263383053527282382988146608291396023917149586551822038108836154964403224631455321728741080627738255832850402939368006479109689152495518401416409631269460029551053746423984656493685999864159589176858943711030792976731830395931609660920914009088823080263999345710940447789928505209746749631240126053279584241584828)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1878273504368476156113061110804683273499992470451697999456067743225962657501328871208755929230,3169272794910591327533938549154,15387285077003681827622637212244965704231334588938027908886840159906326170860355881945830009184688,8458991859568465378863331443632220205527697787036415231303726562930787695211413826954193674420691495983096248,233962301564946962457776897199837290959,69296061313584868383571003819134437452404699456570745533251765144126938830871550915230323037951982592085836538359,8458991859568465378853384736011121966693267873439601016718394445596738343903300131603736317317138241313415677,94324557259801989057960959585313696189881354105934549382737842609937181142769377682315991747529825589440106933371742420640018333700425272000934383297023]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 476997693638778444591811711850736354048041834683727873494272402250940706843847312055888923192075984065058904050254572721852731036253080226867646048157248075617927139066780876765169648110326246398516735050657648049000141555580154405528422471868600729254899381723721398348652847973556552616863735162575602674900193969111667985727099340695624074134491832572620000846256331120495756513291977524269352012611404720860264718149420995342470145865832278003494271478493222968918932636277423439905014444243063678083358480720981666443519185212289114530471166429607554398751745157217306613453197261531317940597426759134495868150656049824632366773721717572991072046355614797049014041333587053849061067801450756615446999663603415405461185665065411274095745278463127674864365822179479514433513788863929910033636525520797789560886535010919199622358500230631705308847236572666300321270860437196677757011439753010854482803143972731244708226206907783243629665271250295548224594631952889545824432457093543178633579883288159032462634164782498432968036393210731830680215669486922041828528345498772737634565622803471906454697425215949178912544992735226341630837891295268170441700403255874145184510748313970962202771835780160578962141950593607925136576362770565941411704225449211648931581116790847428658324582704287420889899249181145295422398671589476986024078601400914349233588776614691374275245929875691548590765940490410064124441298111572729063895199419791415045272451824555942739943150866619844093304383700947856401872810001272785834900971539549579885094652802083702036034343284689956818675354118338591250033537929658754671813689696412442939749809289339315755440001334099754206996977187030995494178088428679053990793695823424755819228624665733295504283630693449935070424367478737447907640445389878568835823166456276986928727183698210441238212136285737018381762951640037264961480935074874563438494781045979530624271974139577335851116016542562314266397139779787583408787016267153725256438008959048762234738990290212467898623941442911195625458199974245129297671367379433921420903394561096260968307436149424139456835525030649300180879298331271189930591334266487339897216270776264552717873403833821779823946108194872451058114620355690295727531323649345714926149163527366191360459705780988299527186949168149114475452701222304640020126639967043250391770471668320718212328097748949363962128611260659042790355090451918605038198024223262825001882205409996092772832690896430009024725743693039197531008605771884598000274382120982745845760628633600400372542880676207733257008337222389306349712130343234838630557506732073171782907082540092659936208307758529333097917061131663127723289718622691069724052019885998266789307497581795126973342764551447011576907118725558175023094978290586833026062053835180035273708834126346235660160947893457288)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [231295732262874978063462158256239452745,227315350220280950139801021908056220234,36997412993723310739679069849526860,29856974723798420806612965607776846,30505942508893287263437985714709079,8190464367278770649642814475927188432268257302104611332698,2814896166957044781165346664106196923916934,4599945386497735098096794706637761647348563567273840468439685100493868480517278131794173056152676285737845156914915287687,29856974723800044570458016686973576,29856905399157844156814854253355786,1607390928686761445184093956375170412105649153577689936,94768636753,233962301564954213651421284744609407826,29856905399157844138796057965863763,26773998929515800940641452321514324,19179936792281565749173969120292328886955844443,3496097431895658550305350361948,107066489577455947733575308234805715739897082639289666769101661,2824648595312893696030531187664689965186651682577552407005351520145573398722643612458703978076946962413739369259065254750,12849113144633727326005057152684118721196913062256237159263,43243523518530599723453031593026400,3644646608061215570974169539427,4660951425692828107193009601521544854548626785446311328354552062592508465177924562740871818063065410460296036,38182514099434170886246355925209995811602374873094816822780952600536472635444902307730933252841552116366534878053,38182514099434170886295247772581441936392670501910130779571228444721359889546474321299299762992854272515189613414,38182514099434170886295244788642023477672817569616641898646187841984455105460169678515438404035872197314936415079,38182514099434170886295247772945692353684994702707529887100638239716811171868750481534014589818898825991166206824,38182514099434170886266729269277009548477236463069798592845917682205488064359844515243053251622212112104598643561,4660955911744164777841549648162810105330683035920538504365438506838274162052502350915255452906036715671626602,38182550829008197860077978200712260187512899346468074559275405541294179555862360638663277414827883514277027488619,38182550829008197860102422632792524437840444895526386204737432957013622073192270484290244817251088108227204850540,4620119213670362479088226972097009241953177034747290478917596542364190528915044552541376225156381600834999530629344895853,38182514099434170886295247772884983950802940669229778170611154831589151173870469667960016300955123008035063178094,16458891953818143569227199245614054489710502773,446097317110909466358948727,13462141313365143617471599815054015888952075427297774674808,29938936276056856999527197572899707,24989711411647997950219589423768447,40288013329350044787584,13069553010992042246355860416995210182237063697913593570180,2308629783948037376709519607059730924839814,281815158995071367797147947480680506250,3733735970368301969457898136460,30506011848043777617684252483953549,167499928754901619341197543169636213649,281812644075325389539402783025867793299,29856964834787577560138378168935317,23853926181988661291393373482099607,30506001942105612037758934926009240,36672854840491326993900829864469401,36347989615260735199092076455142299,2373951369919640836139287036107546890478493,3060325610301572770359120307103,18824324433768419273541641257100192,38182532481019269939501797315441944388481406714610898951067407316982849409244322950074253240266751192682647888804,281815159173334733749390673818695246758,163707095507465858256234090525961858784857899148208,27098557114181036642074975015216049,36347989616469513300632329734071219,289791500822561956476607513468725765044,204715715834702797636837746145348461493,47371563053654512608182,212690516020836410021160769756261557175,304676168137035910117041081,203391599669690787708135267567518458811,4287251065323148511068148277806337868124353599053399082218185024402431945830543937130863177162071412865965485315841958847,696978714186151233517111390524636616238019,38182532481019269939456979042457030518305388993796658888538089441563918891903621252506168824539175512557668639685,281815158995067740428888890052562920390,134831242885678234715287371766528832235170915525575,13045727517036719139707844584805412741384391044381335659467,388068877769407265973052365,16415090826825213277970147000060749493430133712,11240517564073024765137355617586377128340890578,1592496034482283723989679660303898511427812724248224723,115709617115,17200751131121402225923731735716828,117293223237729331958773604885836348815794350695389,44541984052677983956524303715148766,2308609179291400986568655659588873288688608,49585570037197913399674400057093226040873422809002861642216669655558530020,147926982212493825983924302987735618633475209223453607710391198107425213154084189754520252604612879333,563979396236724991923603867930010157070210899236290142406786420649194861233285800039271835607482401383067590020146151,28640545140307069604022170619487210,353584464723875827563219733036420637677,180786690877116401986188172019386983407,233962301564946960096539601562290136048,172477532835062244841273566764274415806097544979442,2703769857682865580741826782196,426754503997075399563650037,249904843351555391124128105038241080310,253903155390880393044806541060623803384,30506011840787713996911619162809338,28559851261625537006045940329489403,18418537597247869988723923753772030,43568042031081268704493527743341567]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 7804455623930485408972431821411063513984292307748051548660675521189885736028069148512345493957281966368550415389204129804827180753347604491522860619557125486492958346522428018561301566016623903227954098742594185745108157113575942563295124897935494695410387836732615506828863151251261374620452672504338629122160226883559038396926402112133399868008281047397267862306190976471358558978232439832957138788251597336164756073483779753619019231742235608913359429233186575974610288561415714110415993074211976588685157232347730844280513436392329388183120425019815357322309359400493791719585261653588462929587327541574162784402531166075401861556326495538013256108942458066453842326684851334563988333087626203803304897097343632222704357740128094016654830361890942309277248395489762587065767781490295475628711937759129742957296293117453613176200302305786513559030248479104787465337901000174740971885155902029100081632256930463622185955046419240381826403350412242023398838919114160454149474436363695133597029950554077447976206397730611617053622553043145110109628732943695063161565458913723611616374056809151565633385567511580036741796104026565254682601318412230551689993354040466433848203320840298818354068969729764728108291265949174578065273392129922261974520826666555370372554557169003930742686810447824858968256014087889887949173532059371200329194686391246658940700114586894247229702238222544401104220862138591851251195210875814588909021863190341579168422041843087991247543821183558765688127067992953156317102891143977435569170790007759599151166879133329569386209721120711144016773852980107604731702408556581908118812175771576986718989192484214689883652542943572125533482394639385233053497600117831405477817890218374367266278016749811539635944345049499356189626061744488192349109157486564474774514423353199588444269601745563283291312031105635486003656382526966623140163845080593313481008837848131010658117534460927566088701765022552968993843639541586940145168397451333464697481369440935267712199032153197130347623022277453885495031505565654385076126506257123010910895602297939316889118653671788439418610624907495644409091790779597491254913640488425456968190988349607020970578099741955550767843383786250683171653453862936073234790612056644124297551589345832602227463856555891184397929953391000373406358468858458707580436642562743038709994739640253332796704356930678230636201821913275164750267341600291559147720435848455394608324642845140525411476773304858662688501034037058246134342463617038066433854369911471723731902732019599742318313801544026519666304883600987577866228090695292053392552717321080271358434577755687612410986880360774793769058961727196436962203849026377477510249500374958369341360020851303522855433354518331721585274204332089441752501008646571509391837898584572928880303829482427313384482925343867889965865251774955345122825559277627830687737172730807678351742840993307795898849091406282392070348833111445039445145804336372582854616970389786771927201402841685910806398398870735927798816314707057266634855568445895611464906281071973478863368048205374645955285215446676005876439007505357325653587824223309761772640605030958704501139974923535127177103677415454019880601338484200025561453829705548030925634164)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [28559851264043388645290593989174286,9024147946090807689510450378635171699385282889940545577999,44461359549411616743750903688963090,373574903601266207319237651,3763488853013203693685460870165,25963197755236404044468907309573142,2009142084206316353665429595411869469877271,3644649027684030463883810874392,788459602835098024991302357820219149884684348399464832294994176568574758130680285327700482432987757126681,1219686991570862150468904830243320515011610,3723869935167637605399876248603,281815159173333524528423154010167714844,16458891953818143886143477998843851591206937629,14318020414761881342623731065165569923802571806,3723878398533656487157964776479,344805736732530968753726951619224849265948691720892627808270449236520190273760206598962887948846064621648139031520288,19983776307063703390506008487597511636887544865,85080409446551664247694254936213201954,18057492945861062742178259642057570633366441883643482217722839921913656237396961906850382564566052,134472423808343525672186717381100619281996276278309,13462141313365143617471599815054015888952075427289453175846,1592405421380752873125748561815830251067470930804253735,8478221253777206430990607925630369368302364634353166233467363184043964209798740874318256766297128,87588520700018228645897998331171190035591585080974305145955369,2562385145275783349769131862256778456742657620627998575506675874852854399616417639391683027139167194993812421210584228912,13044985212682235194463332020877268883933858756115729294388,21294430418506025786934206514259845263562551551954648928953397,36997412993723310739547111274226749,44217762628805878349397486129554494,13045727514478734424337981042334009654467327545787353736255,1861977216557800267423797117122670155007709598381976748082662619084490688750846171715093144648,9991414494102374362094068463009369012697048151,26936278010966315509361283783074905,211377797127974965537253061267374958896891711532417688732210152470857574539236903757292640,3950180214497720062901951283158200701886696556732820161171686012627729488139101281,1053711998972627876073664464152440909164230584576648290,27259955420142803149746264218268229503857760610307846076045395567279994686199676806243,32291636445128713828308099138692196,106066542606493086379902592935316510124457564058732461224698981,28559851264043388645261990043362406,254547866806943696446815584331814064129028424493272256313145627504419353568590128020054287373928433467381127443909773213747487852,253903155380969618437501821376838476909,253903155390880392306702568941386441838,552897581957239312094743880437632893258549784484846275059507734288267813026467298537784711523414265339014535727654001,1592496034794521374706001814838440868686768037797373042,27098557114181479363932744042620020,2308608514839741603941840939925627305469045,289791501119667565757524818067067642999,16415090826825213277970149656391896107605075066,2562385144524194565075708202153800814886679925466643265576677152713702901652953080669971824770426463673570198467532399740,28559851265248772635991076624147582,1677031148742631264827867779045775517557888,4660955911744164777844533587581268825183615321181896642800011032968212335570392609862935081720212599181780101,3288099321908715335158465963143,233962301495612646489965377941788435593,1412935948984829909740118746747553524223932918770443402,20156086553015955624746799123500866219829334025788997853432577502594596488953523709067,561516770812711803966893889158207775064443206854868863782523565954386525039095416195035555028468330807911811270157459,69453588510942875143413118449416707643290532309386875454919524285752695503228750589389440987521197212,107065778460608850265677198616495065101089477778196250826482846,1229729234469964906078877940054263436208168790493551633974194800142345328003353521240906301863203931956387,16950243382032016258489582540312572082906768551,233962301564954213651403263748224853162,356243407552692432836389369606797599916,289788985585893656755284062024847041709,25962752060549764190503218990458032,447606166437974528901801482594923707482724822594568421091072648372,27586176753566502289896292148356279,2341300876746955265890076960502016124560569,134471621324560886053047330692977217708696526038203,58752733979435133547250044259420081426494811766180522652755078771607938240,568964071288992016603691921204382916973353008773510941600948984816840502869338846323752803916318618264769,25962742157029449979516414812234946,30506011848043778158188775535846595,6645280840870082552830561958832198327430190067475116532934,2015935775231380274365944519738116766507774041619349262059597633984274179582698710,25963197756447100751516811624719598,281811183622982011441178835392545432816,289786876145964189709578563828674340084,13045727517036719101590237639160722680409099958580824581421,25962603507745049944881226211435822,16414992837470811285772379234982570520812627247,244591987919674398055284643813293204785,30994037522091017821628415673836850,353584464723875827563219691251489121588,244591987919657472651088220818773550389,244591987919674398055284683396248675638,233962301564954213651349196348943279418,3307929335227231365466130163004,27098418457641015708441358163715390,58752733979435133547250044259509284407288934258746665525845672217631860032,150114232937276837908296805212865402239698618745998402354955744923937941184749608358897112942971725123,1687921514361104516017138574120820961125856,69453621983519533276817861474481790943865717830585236198872024052535421097878355674983607895286982113,29856964820278106541585164924265954,180786691055414826935007816193742939620,69453621983519533276817861474481790920827850485503442265541058812100377236134261572983987808239724005,568964071289016462530473802463774670824795456652204469291980801093967054499204283448378079518423659947498,69453621983519533276817861474481790920827850485503442265541058812100377236110082318595831486797161965,568964071188887994655573343167472491744118417424380527176603444712086673154691409131274374799150608328191]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 112414286374513159774249829573042656513280585419998463720605760364726745373512243287537419552687627413625619066609938775510956759100340701483952960882610575787352170296369343220749689362453302105936018929743175862600781916433066054665965758413732363620306101448422584612321221991668193198051840908809918499099732240811831872845304230280566931094440435216435220306394814010122377398555748764361426385007719098765893069976943254121558972545248076640247672770114305762455762579422763783042681765159848425920855298108400236894350159028365025266274077697839088790568089704738971977912030038628515213665747463048123705061697932726986037411978971145148967820378502550219454341884045081950904364687270233920924013861369044876848523622866823245036706429344234091329321613284132748494641540747470421353172772256171945513410485855855428395425729902682934002873286662010928091794778726551845244743147083147250363617914487184533854125355336086582730995490764136518932809333893820834655774538691448219303071096939403499416805862193895989086046286916712959234626664049184200837226610149503341696190549895784376903910652430108681681094585879722832399315124794960349571551031407365639928696821159044268152230615285401258829221757600133542395721884244047623722142139480455063171807763105182666430830793816311810640446101473728672096864275574802860404855245309085220648512650333699317612331671138513825585253460153185874925215069051170590063250726502772835214562699351788959495287016414712207020750232883890211609943803977432433596032220931998204992234739368987130913269611232826303542014567163682825750388056605615790990967735826463339693723262374109116001592965941631269516233539024865798175698179368409943356460439799787002051941041884893317767173362409982453944141501317794218764190015402829978734803815501813468153004557239760105020915471067772948618751596376527421485096313914858484441913189514703921986666767061334104313777833065881422099125953357850139057713648592635800133958720678697966270305038762776447394817471546193112765661657813964817737776556154079843848339869966002459803700109095733709131200064499347412524734775070105997139383237758295597069055561917748301865257178620918715173477470691101302901032996335159866562413343935323711038681978803882469559560826128044148766720409961966272542104673124289590514994700325689064367201841523875870162513304619337922379324351567143371994731024422390590638649570803613391093080307288213863890093915180535021118380245142301874686412303345372760264549899211712183133105787728222094972262738141966079482694579865934101660281137514679111235502555416632090847099402505141878274241506842909273376069410402928795267569239844244236748245312266716262744795375416294183650055578480660780571333940812082642752146539254261721677211973944032426415784974632320228480362561193980238148438025588024511745069412307390418170012060255076874376106443539597114505883166085266535300042079074018884370044423991386008916465220282514384417605006025150837134331531969330965619070672837215971773206608394170884897888644827790631206333629235752465269929633573203658894594541914420999010976699366721931954672325736487024150859223993119367450504144202191762776589028653265239478475886200633625636334513434594928248672932593936)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [183035108204397295932291548351029052240401331308552910888312185385986873213655787644233225,22068687892321207279888501615797827,8478225339785099276955305355771702993265118467468681917180305030773971830579844033018521154856517,26936258217225494326579274665305671,4660951425692827944212723177844219054071504869643679137866197184125900511435239611846606417285738542718363210,362782956280731733286293565890911333127617709256016145276615464414671870895692,362782956280731733286293565893469139426130966961532803096685109480503257605710,253903156014802173287414100580783334991,10397647096151552313887263993214503698352786783934171588179,18173008964243801413402532222940510104736770916022544996121072025391030351207000009755894030861294247661577596869409069581917389326493279,676028851320972059632882143092523565640287625892506290385316136247333483696557448996690723746958517746411672277460576,28559851256788653135966705682490977,180786690887019920381739585985157637730,5516518345920857878089835914855,204715715884220399208252957143729350249,289791501119667565757524826864502842986,24487568622627189143082147351732081937617266284,2896563935180319389331789792725976390641265,3644641772357612848886253528693,30994037522089836995798518816286326,28559851305147899529860511980496503,536890516811511410177348208866937488596069485906733077671530503150656965645882973462804499734548703313990287543772792,69453588510942876296991347927208567484355075325888046849819873612244223841266868808504077414052243067,36031827495234866817761970658309148124831329967240326371040694400637280020799384405137457621907421258636631546351390495450756,233962301564954216012694591572492166854,8478221253777206430990607925630390760665176917865059136938459126998405187995569591277635839829797,999812545012223927210835572253728060613262038123259686,233962301564954217783582022648610596647,25962752060549764136460023461881640,30505962323187766345569868097267497,348932166708926524136348511668171515691,45367528243378490885776384432502852561342691641466169874567146540750740856308097022828313209937142448944949135328578279417645,29856905399157844463059628914550574,3169263123504034410500541163311,66695873811487286320617426540375675696233709014824008359716656,122767925088587748016613599913852767791780442522581089801922120015266956897013427359951060461253306171,360159242334559645980647784644757091431524031127551425873504499860175707088608644932210067802967586805692872942774012719292065618,1682436449519563788102296553137205749131093,44047383257641706609616029883239868245221384311053440935039236328310754247490765208988297552889374086253347860296968643389298,1604408734238964923575778960157139717014373053010913144,1592405421380714755518802917125769275776385130293176185,454392566466253114062878031897749275257669353756849131385131568637105148779930950782128874708258721700865468379801469,1343993990403201730336513663741546768177307027759441794,2009122807885328968551752281799727373199236,1034939117892725394408033194046675948279097245404439237483809793792958973805505884664795080581,281812644075321763057163908501019568006,181446923735903322568035853023434057607,281811183622982011441178769421579331464,4660951425692828078671022909440082545386287727316955817466033390455554194483355073815771485758671823766136713,69453588551685089675232213636751152746113471308804165420195313371763322471650913594971437127316907933,4446973215697935447767163119557,61753756844153426402215850685741087178066112276887862282464155468832834142750731556829136253063774436664238390860199116390056656115216340932919773174870796495071231]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 126461628916449024662211003235063541599225060048261679090106597486674708454092355697156825457668433713939235060875050858155484027021520371668770014873840818241785346857861050555659452899962095731250876801618521484501109922381496713586289487449586038000352093817523719097595600763656883422008031467440888938560681972194209498399433441131743797930103984224669220539172188131214588560656835444205011929619751200991469681983415053442697049184033053249953584024817704587146981091506425935530146245838716077808504906787977086011317655322200443691160298103360136205066419154178720318368665854855283121998668119225512419782738082988982896438848826544173509792126681931736398793703167950616598083522136156440568195917752368152178410732945586584878923148223356483265562627393466092355450980396398301014718460401572523563430530061889476151948450172978779018978578741871949666736659408286052431351279597574994933062688605190163850255986109680909967385137059805815530048653780999324847436235436595384015905625163289663425251684225886021817309829890603635644402701813498128400369415280961199607693698665420957334791594541858318639732950390111739699401897709030663359468230247043732916886108209484918438275584028676706350386568246770684083201338700061295693333081359078215895842418373637567239291731497165283127195061499317919711904701510099600990719978713304866525802938973178577881316634714563366459936870046458837485140021914713873031228078892609936725375244677266517386279518732790562103032610768153746789999298800105232011603523597923635818347402480730344002288668615760174954350173476287313896730393524731598753007702649278518131478031224036022866921427583295131787014852734075579738129104725569575655696642102727808290685024782610861245692732262803425436736430908098585584089642889610811147369491830163928957229605759557853650716993685589415868198810349248276241141684343500049040746369443633242054362524891853700505233846498959960295316264328731154737666809163922199207732888324199196045935480148689175826947822780483078196580996409362069732335720765811617361565520738644203119997956980892272242973689017172193087678826513581022630964928949363386425960761692785089189069649626492502168909087245521669713180885779098851647629019417588833747001018802748242240981821232258152916271817130144996874029856739757542080185679752327709286068681981075153080416832810327122616938735189109121033231757564577231492534595924173871797470095339475458832084952116807032340833793390355019353101466138212486460695572730528462621067212621318958600812752834062728682136360509162482743911776071663194985235392098917584512184090827223284834202215645333009967431371966742141472302320975902938948575342710619137494394257881360922280352632324695595167379965808891468612453034667858449633775602232744392718563053303082117133084069075508386593629238660659868595943162868752521150731957244512376843912840833752457935738865460123653739922205379401415962966816177226535364856825922889462881381501860091796)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [223313554742514342830546685723882710503593426333044458569145536578400178595163827621603503,122767925149700321461837678105564737623586043033591631154994099115736290561440126877874502583885867319,346278497435313939672508409063586048399,122767925149700321461978484905463526315741404502747125922812255089690472237017543012138428297459640726,8239073563899788990402639434801686174044062919623408268614258990631103131678304113272978796051888988877859269,1005714842826345033415374259035358245051210170721244111631878681353264118161095563520475119008509692324302,1005714842826345033415374259035358245051210170721244111631878770588913350196396852191044998293162381388271,2950424527253332158805345512462821033554795740900096725584252283154602911684986023393336227873635821362977537655023929377802055428607]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 177089939400934917969808483874113309972637339810566510082091645444121890657998577112509532864689857124463070522900973329466678319449032309765944742503901124155007527073096678297720085857175667848224228628416844624970190422670580323691322054964294515950691628894323471902761882464036093964876566073620558891893284796766663180026282417837962893834099441758468442736956947159730364429718876137135968070382761191626634069465626714983478573421352086864673200289195708727764842655209122014194290857033060890089253575915368817028046777366269873504513574354785816633596732526691354115347605358747755043475534755596121714932013528653240495268561696566238718024046925613840472983909727184404370663017845716356694155698085846308444706451965280093312791251731466837535417601658352027629215390900023038568600517135175964456082922684117738975739538675767931733766213529760512177697103999532705782218838444424855857872976415549366933988331501615468214576310674399826902424980843335011877970886252272324691143249587051897773406500885240368577729531936004322312524274086341504695861738335853139871005462194152946566812392009241337095280691175629070715843012996789861938953021237869073624286575838713213359589871396173590318400352297259037707712899841550751990119819365389513143861214198802252638643650890397187152823167576745291833381669945540392337164179462692784336971191288124463243036006651755488102169439322451415886361123325003193549964272252443060139758837361658129759902510470694334289518970246459272550870897708155141592630695216077802805490309479937850140819718306511481019604569545513911329406981809463287835636963887032351516737159353338092716623876234851234877135156756307693409362541997958137464430921374402533808053054186415322593141630450929087276325155795224344530854076882433572388384429809782869905164883369570937174343898167351375508955890189272851561394801839522693460132741799095333186973241355075972135254941288502548609466118487614923731624437365149300428800629512799043582698659283962185334676772271734796989781572501215299499910418304057072081386092590438247205965453826917970394123568176412971431370947545273649877693927084608768276581383407130550589953446644832212980597183878905089355022998506509031276632678546432011849218774132127785846934178637076625447150692815327890007528528152062268319089907895764397595196822325051222930119334250885161783650511634369972116235568834655008029679046338492660970484916388546140436042356525789002293246064816169268966491305482339261410675066080263545875760895238370197741305515964936987080163293411018832746836477175980022986546910171856973181836635550348217410567208293252571621408644957713367622546132989442704628306331821649674861230733067593078689526855908807108382111941375598100)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [122767925149700321461837678104902129522852804043120619095688315594880873798961860338496039574548097614,122767925149700321461837678104902129522852804043120619095688321039398744533977275752489758482839481324,23851885748139876790205705670228317555044790936105626923854158237306161038243681233520907765401665949752879121610661107461984537813298175]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 4343873677042179672485296358577834841100884227302420752513211316138206606284652402782931648554055278023598844472994273017405800561011427207296518841003732567409277987323732005071793490192047916009409805037008436249421344206779172074913610405909233573368096588967163199965964219637870398014582281578960713689592315088731395020583171181388890465025856691572834848859073655229603249423996766215664426163621760558228814738319128029251052329667274241212213118944244735692243043836519247426654801930066302287758804761458942779368471057032947369446909185575076019305837305936994932420096756010975549847017841600759914077990647829614313282814799740018661868231130614314031383520987777642989132609387865413590448859830855202568738581140967955768923138661783621089549449802487676921642880948637670681888597338721612194751555968175463735872182424649599670852444166220491017812844507471868412556388253346288672123887381374911412559562075778202402458825333729082414270772814263581349428942867041018661868480773747407315511454096028165247880940153635576490133034427350067890846615088630826428159073354322944668291309559947430355010616480633668938531858330288811585903083092292752797930050794384790653517049725910413559937308210879472988583455758377376155099151614957097982806557600258434561992740908339521485490401852634425561661924939482821331724516502866985671197549243706174551844973138953444803484049755078338761082264381417727655086958913770116220994983769344779924322964521337958179395321984434047852611973465009531139721368041083877170690921621436051361291298598111344776786068682477984767109534027590412949030740357146024886921675678559427056235366325791475728134838727388955174183349636597026693555143152903909251696719374209562031666792807986923086057602543356111527099363622781269455612512829624483562185791540511401721001679217092676140784080545277967393955921185224448440895521864243808631409744956245528672964979386571345068794332790689993121139727722057812004382939891308712331008334129394638085147358114802537727823913202155410713276747196665857056158520222390971886146324994516226731935998281016889463387811213927229873778885467892352721135142150296159284423483296084351719446203101896136286339254143516682018504580265764591616458321229890894504329573290571707397399919811583959779337589390501981995329786379791635024472137792894536208476669979403229519025224155381244643502031206851877908742130684612006681026193437215976935368280709003624540885056727410815057904241867798514937165667783147613830153231122376830319175428628498892172719144011390581457467612808076933381051445706708261039145529583548176970298239769431425740809147603567340658474348681446469583079809490043914809772901114940867876748669374940)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [14986318988000527522196982190539810732770117681044997448204136099419306761503381973406315253443659,826535263452120696570778876589882702787998557608896828942545778112807571400779448551635667515212858240079,69453588510942875082675060126763985865132971084621137784564639203686532045521383854409342189790407841,14986318988000527522196982190539810729957878011903796528397197588860187492104680313322898639138178,14986318988000527522196982190539810729957878011903796528397197588860187505402864329083819560906197,122767925149700321461837678104902129499814936673515901160629842647942655915514500498175101253875510780,1829469187222200764289559528731907534877135430863048851266549874655818308346970864026494709247]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 30451978614438065493688596949525140869983174508813398972535662935371717443100842816340155746329460566284626143870303815303582397990040141685679867604707113029121994016636293358687546733190886875252432837054643593891620071719450924967992924076535957848104360172301740557653336875124946995514247301697307721254595354405402642031279324368709739019550347762806892386726254806970366186185479467243241379036411586732483417768746010645063215506052924240568293581103749595650906023627488316862839385945356647668825969894270553780313351625141643276999445458363911887157755866661212988376040338482370076682989162078817611068366596005201946256681957101615449793434188663472007964583958995201494375246254336796899695574998073439263786327772796333763653505227189392854360230339212669401802171904845958879521741350182385048346394762788511752748486444960698267257185068954400123022962535712638996099378472546118840921468181923891057987741086070721040471281755591684929115043770423250792475193922715443397063779966270308361510595951542732134068230172794751206184063626102571008065744698534976479932468231833786623368068551384479524069473508082885045912476452178648607960067774779379420979602565684480148300330690045145126733118406386033483714241064487911482392760572109277259499124103163390797603917135674694068805298470008392071175646041400154685844705015171508661891159401838743531353980155350553325419633610983514981459786413973822434988931775451915701345224126086929669664076480206832601888468484635580503145472257218011424177960869533284316894179501102863327465089352007153937353264706098011930306135101359538766471662414075684333819711099978993655172870047272581202787879766363457880962115606051380648695737786698457752081922419676626922823865713123022180304422903257199743251879665525711746755212147046973335253600208578832283390244432403646138122262696167324454117171030452165790976203914546844302739523733455263652702764620536322715979746966972041465096646333862969565777416443074091637186630648965069795829242187991306728829331173242831573623604422818994117116790027771829262807413617052527333331712238511433910680326913031489647860342796545715100663889708099511966352095166705565503863298060846764769868171550644084521990751321902289555045819723737215887378920289170391583869825016210064680280578397315601047471291500526414966245268794349159610196659836981691425031671672242612745729877701446866179824256725813996562328286278395935480943807774919813401223128168023721156211947573187083460088632726634076620082948104973043913855790089207559508794731662095482349153173514418103772229958759906621376808509290999304281703351707168296019711762824272869800731794354791627616325102279454798330456947281262276771876970751058028162110646941869825076192847909040860370644474162972777)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1829384642089908144799436302556129239496811280749975162157861033796409604641553934670570303154,30506001937267399876005604162711219,568963797081644056551460743362887861985729321610776041786478432086529874681628048318027862474463046119092,44285028842862760410924507554864470493390971118376004767851851051680673461,8478221253777206430990607925630390760665176917865059136938459127160733822108718169529516669644470,44285028842862760410924507555355114110347998502566867639818709546269159095,40888090232352581659015770458275017811403978771148772726185706085874670979013675429935505251401795263724414676665,7339764534965310481204710695270947673425607634575205936909351544732741896098033484995844638953751184735841978,60127351070435823462024916938596307500398402015598064456447406505660719697848505911807643063755837410913793715899,4991221952191477253297823542269899635181149752337496670676966074935867476395781570705467693986482240721366716,7339764534965310481201229432616079166930519955546365509278402922478350374264175938853282994495815648391835325,3644649025912854795834472443582,609280023460873688146706975374743607810198944377135824057246835319319759896303836849690550667865088962239,29857420399139886651762124353089216,334955235183432348950657191594188945911021394093250746172913304255485304660080031116279380123138821164670378357927617,492563259969010265800941498432489167932273304062950954668914422419172112664939442473491370986668421800457752123911874,492563259969010265800941498432489167895217120525638857048551261281869903064728663973043353996060471304796489367269059,492563259969010265800941498432489167932273304062977921197599802343790948299903192333567028062034424907258309128597188,334955235183432348950657191594188945911021394093250746172913304255485304660080031116279380123138821164674777478180549,492563259969010265799873492690323015525838007006957225443732365236786896904024765068287340027069475394884423756394182,40888090232352581659015770458275017811403978771148772726185706085874626366634242870657633865935405854166857395911,4991221952191477253297823542269899635181149752337496670676966074935867473070764469921226713460473908227583688,4991221952191477253297823542269899635181149752337496670676966074935867473070521031472664991071166203185704649,492563259969010265800707874850435318392011348563784731784719096618586464074334810052462728162798958215749390664052426,4991221952191477253297823542269899635181149752337496670676969728779261787098100996622537777925910083246599883,40888090232352581659015770458275017811403978771148772726185706085874626339395702537594695281592574359504852987596,3307929335227231365467203907277,227292140693090852957006467568516834540140250084215077534219835724051086519812781224767182,204715716399246984997026656185748172495,30994037522090575153813840025562832,28559851264043978941092154455797457,28559851264042208053661078337367762,55317866131441511660506344839124735568387256541642733399644201070804695071761741554606475929219200921716704521939,568963797081644032677274092558452007824335907316945423972760429972300017303318502970245220157437704777428,1592402863396037503262206090412743334003972336822333142,13069553034742291292196923496931323401928383117491194408664,2236791836203323454408893272521783302148432400137541830871796925189989482252889839902968262361,194385427414638031679541371719454257294722452238042,1508504272357902778128434521025279559029279753331633846107777063002420818344558127238657929004232389839882394955205348391268269534939,492563259969010265800941498432489167932273304062950953023409865097966070509970259916140866003932556166877888775302877,80719372436196793204021361379822173795695554800633877733381360963060936044957434631079840264007472467146031869662,395289557171661395245127045118050070748591953219163066876659417745210561538059043389529020792868052753363651212193508,213359998242692166766437574504695115496,117296836394022231744921390758612156447664445665017,48253119771932689793712356886560028471504273526910797736832500186202737236418564497785621595689404112811338084179,2528945550554058747860861641757392690270835639202522355705424898729951627599886543898812636504244974683018564201377162180163820171093,48253119771931322661791261096129587705884940476990965253692536940127506273070060908994941230308407327332935774082,3238212052350341896520430980652406045452347674867052806246114404832486808518857750184343559896088382647978304145042026420,5890273409659585285863190626785160220347090905429879208680964711044255395076233898252589774255221556488810480,44296126687064126879792532204411385302026530763210666621451323571223416510828815534393283841580775411405257823859621939490815]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 148822782492914909322470227156997185509652372548489862852392719206192369493219591926473998160313398999990627548580006571098533144454011748123750334446255190209608888344135036971574349356696173528748294139576774040072165351810425615844855275008858171496877709319987217700266980854141161147477222567774238680506369835517641549955343265098870698396550710311839803947639633822546656778653073986497768343305865579294280474323596714747982165495896316181685006906194417372529120505639910554184514106686549223386578118514600975278117366900306391025420989532948348444062710436726177485845556765636687562648324121933265222260372719455378981286506399916135974640620282566849580406386494084574207534023857139891902074603444865939684650107714851120721671927559993275602273890328592654479227811685828327752608131330187955995253588365751000329426476343563574714709316158494768369611783149011778036519091296575252242464782866224866328737041108050330079902643783727551952811842582475337068133596450061845668979430223626819621560724477860322152358915438357068038972670583954797897194767013742758127327913125976220955683801552363885381978076291415259653645520276990704520769519388890926212141685478699094219159928697030519465836817256025905548268471627575332243917681433408081429580033023839587540571913578053509167632643164394994716529258386094333313133501664594368717832977034074841290401844722392500764513176882259490171096072759009237375644166420074380223414423610324097408970418244656870287431135474118301987367617214788976312780624639781240712391544212569292977973816841199317836773531562123876810813017298114603593751947966223184282386404521978404805970836026828585678996841332496290810669559702836655599676799627932433679959655652830782487319765994877777558842739842121763921318743756380324901719474740325294272780660010348023278990682887469957049615888593416382107746254581637686652868522770233122759222331342964256755783080947187672997594069329162227630043887971984859657417196908535409904935081036777014325533645477328106133118794987319928678747727022065102312828555087683076925919362462955276126746941144855448129595350563603440654154873868997147682776044196915424076064816501271223338595742479896690513789354600324099365270558348303873611216971728479203756515704667559286055489214088293020861635531415618553576080140156971807656346452555031295716363267955388643308991956418044407390507148763761696520815411451630176387053908859802308881472049524259907768996317717754959681149676971373581782788354528345536706869981812167856124578755920981518555602429445145273928938734108143484681224210936615290471043677310828530622830691834661132723677266156337053775915955454475374246742734370168243735219881614256014711313204039211464172728495911095926666232255737726186875102492443173261642242185898321655706433792650847860096927963667063992421813796157739191428632919329466294766621820783647080615864693117364813804091701097045153098448692682781282203124405361527631243984885815951947615720911842839132)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [253903155390880393487528398829653045357,2824648595312893696032718571945701222749885281185672817545481561550550878381332967807656659961447580015161794285059289201,199442039394844584006818718596091255834341404693608867860001438637984401203649177579696254,38182514079275646952932263618128724603060448166803991488276020428750988981084911584624800279299875496864019230847,63734712477577798431959809002130878508443214977365995861992000284352876517366593381863295179292683873596540563584,38483182627592176433738430730320022233655823156252817334424103594589856542259386578868673970236508288033033924737,568963797081644042625013889911744377258922163115713725781554338844370733237066367351726613247367546253442,573444107586028820779002155887899254328138352898910862511763161416860519222330553565355792995472656937091,4660951425692827997180632523516966438929086702397464212807760980041265502623240163331055415081351117514322052,38182514079275646952920039412917063644514214837678309447438116250731814960469845620033647281058966667580753948805,63734712477576431300038723655974099222316275485648063363687549995003378751940749333901944383584029907050117050502,4660951425692827997183119261115821136247930546104567493478194925945679681969162561453796821247931609717518471,19262901058287587801665053583953446266318046928506883859336297289479515734717650458186998179918449927151897045328893075122418362748088456,281815159004974888111431009471082803338,377084177709060524052372870534395151982908389015848704511863489850858924976774858888874643389980297069670291238564083400846717071,233962301564937288689874595938543906960,7798464251601472338107999569158522316101459722443093278073185058876057749736880425406848082945393904357486740,788459602835098024991302357820219149884684348399464832294994176568574758130680285327700392356597163208854,824295518709942892360221434309314258509876912111711225254187831669117963652223472461123912774034068189335,367550364733101961323340660517142540440,38182514079275646285350742968228471501878171755875304611510847206823457934933507537559866464851442361911994331291,29856905399157844589162622336020636,281811183622982011441178789212788633757,28559851256788653135949100611317979,100895417901870202218112655833725915846283242364583776796372136583843531769783220585009307809183019269,69453588510942876054098450849302927727365468628623735310698144498577975716002115308128990241025536262,568963797682402634112044479471534992312407400013807110854289878072078263430707942491448930113039060021511,12316335193099389919203205057827870586704497358957980565963395579082462374241115794068517140148488,790699347577275829201859800100787594338052229653142436384145952497386901461926590033032072250468182634766,568963797081644032677274092558450572207169299125216360731153524356613364095141343378434682145674157469973,184143587934314303970756167117343696170566376199853507196987047781421612746524650838875882348277988499938909102794457398420549914,7339764534965310481201229432616074643470467212213707885151327405922086593640970658874151735891720434570342684,233962301564946962457776901598420676899,194385382834937005431645152906445125563963297345828,38182514079275646285350742968228471501878171755875304611510847206823457934933508186626690388900246682844522459430,5070913132336810622118587707688,568963797081644056551824993780180186186526720718305451581473883368852150841862763144853907027939022713129,568963797081644056549032377593975347528135572472114701084506521739354564813675085826013577591453491769642,38182514079275646285350742968228471501878171755875304611510847206823457934933508105497051974293564987055517315371,195846884412371565063877274687996186769803586941229,194385382775040662145673589855279903750147654398254,191827754909711582038817141398026408465749772448047,194750758178919564678124394737186856765552502878512,413047157045364816303260873645753920660072388951356724233843618098,194390913430635276767654284595404729795433363255603,413047157045364816303260873645753920660072388951356724233843618100,69453588510942875082675060126763985865132971084621137784564639203688154786864244613939166818827612469,44045416305794837099736433105885524329382348682420702878064857803585620430180954406342876703681363134560670083639712292122934,38182514079275647820750339704620134538246168515802994841221680195241712145118364390772290966666389944169949933879,194385382813152952422763679249247313798501515768120,4660951425692827915692229366238827087631612763168372144959820215676691642447937902114430896342025038553264441,30411136949495959746353179877709621632921562834329869764111991846845585676766142038235048613759375946383844126802700887241019,568963797081644032677274092558450572207169299125216360731153524356613364582008305548903319700200925278524,568963797081644032677274092558450572207169299125216360731153524356613364582008305548903319700200925278525,824295518709942892360221434309314258334630675953435649980980553793879096749006863982262502261392677122366,69453588510942875082675060126763985865132971084621137784564639203688154767057203985282990636416479551,69453588510942875082675060126763985865132971084621137784564639203688154786864244613849090428233691456,6752628889271852174214933989861902404277294497410544844659159204999409615327685070158757750918482249600053570,875433937603583858302689616234447907986810638533291841559153717571,25512912500907181374263389925710828228332962704606664614588740,6752628889271852174214933989861902404277294497410544844659159204999409615327685070158757750828390465574908229,4660951425692828103115454625453915580607568588362825873484167446909071653040356373207290731487509538941284678,312791155337426094369593286395727638535971670589189851754965472743371936236861965055583924057826260430187147022152007,58860034177176572746887712721947580113517205655542323788217825973382525256,4660951425692827915692229366238827087631612763168372144989752500762912143089109789918119079868306977095528777,875434138617982910400231701075891484068781029600526472035036148042,1592405056005365319800892235745519293769396334127853900,184143587934314303970756167117343696170566376139115459729953254761037697551825936689546535787317946023715424688827485416029532493,69453588510942875082675060126763985865132971084621137784564639203688154767057203985283006029847703886,4045165139252409084110086733806738546716373347928396191586805641765788386838208685766833045859663410079021398455803294033,24345952081804209314191070244379168092627215438457405065425204461071229972236238860632,285799435537612702230394084892914168153,199442039394823774744657408079561405940999301490761525908240044438919075447696538616475997,568963797081644032677274092558450572207169299125216360731153524356613363851762331654928920100506335031646,8478221253777206430990607925630390760665176917865059136938459126998405187995569699383818642895200,38182514079275646285350742968228567843610294294449495352932925032460961928455575822911882436662604680735884423623,109644420801002249915684185993068292231565318705807870721652314473820403627707769914411074863841259992,898207095201810431309770570756747909366669402304944748577791489702358852489174306231845220182603688161754,109644420801002249915743471542757798123622187050132318930473188705969211596495972197423126386216907239,8478221253777206430990607925630390760665176917865059136938459126998405187995569591277633960784364,2223853053441073011899665380534195154515880518778655245733268822806434229517553501395387351067798634974583494384531925019036173316600,13993203855017284720520085200040927537009132274107406999325847945020814772154276608218880026335962332219449096666715682529942114742153727]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 288293483466636043130826301635518263112286688288808931329009634518141517825034862083758746967520021054974804276318044923311222854625002188167079096294906958925425427901617878901541209805408069224162660318843153199458344847296843689592053319462971900369340007507514427362767952841624787517667265802244124060108750481782417587230342069450250783094614589774333775148647609682231659794779532272680440696423555708353488229821674989042573458204301886969885309671992169963175194891601223763804229970247286511061367430733328093486562431894015510817585964019317035765206975409902450166055864279016842422354224371591275808585445989119679808504499710634832258268317236310748442945477095497454144976787337618473820462741479254995227498880515709113148711816879380408457194216501380921056408839117862206051299935799761322443137151310736175066113436654150910758264635712553483903628109926146192269245055535463309616742698953833737789104967803850124296477893316876287780093877668500270213189631786061424643429663591505982025760319411807926667728905438825994777153631637084351711057569975295340199563281358278618983218240960321664554624826586061604420191553339310350425623831090444162425892585405452329910300537152908651156966297710236977855140064628156067222868090015695715162339854030967307909167785562437484564866779050977514978051373067892878474971880023500623566835074031892901587030615116035965838468821566378556075681009351611224119718483136313239076012845316745903908963233553796703491124974688073814800610271203094665614167998474897547359273963188026875710714390412155571082048714118055843661778794324710651454086385696919468195171177225538118892032870628366998807448364172017986144819958069813079040036463674565704129923229119180402902992696102438811161577750246213385935014504349467676342020171282799332194580817299564261972827263742427239369880488491626544205468320488481539817412171450233640525322182338354577260810423406495891710641706527683687491746582942236268204996468639177107275430086748326301843839282488643016035917250000776387958431229672223494694871980052547386335297733188105676318256533931845439369105778047989631392638489965607586511149106674936692990557283790599363108951120110343188031358106699197593478597182975934117222598777440188257734619643254683226481419365071597635594480513439399575108612887000149161165078205464795851503379201477086812057542353587673655793143438750129066394898853462206481838463641311226214117048018401650126573916331230920835288011125393616681635936804784475147224256212410905140709458886480269010971478224295562385714975039295350784992412721596928632541881911352911156921179926421989424725959562032522171578060130713312855841010477981625161552291483876369200434931273224275845435767894271321752204274124428543603286397861995309453299582374166264668886824914602331900403527049337826716646266569824148501762409070808760796011825169348536288534209470245824237302219120162456409348264801835058773714737785228074684544269151134679060238809614495686879835668391949994274105975766791569633417618363254283094913915463608777502937818280697659741718785650284318564016651266530014568582699766960838069839501460726197556454904276)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [69453588510942875082675060126763985865132971084621139611530986854085869973585559527898588773317980705,9048524186843715864454692254182913133136835136427309478875,4599945386497735098096794706658132007111908428136525046648475397954225858581970293436544543528318207764955428533041214429,1633829188361797480517665516468828936035870314958045282096791550658388999864273610876964156382,42090544034732784271695184523831158357659752407335525855501763822817673686336028567948738620677150868588596409312,26531454585558154518963945754954517142791301842718487846952269860996244109299188773866,1112347978420169042432943420236028126806694406179565601933939595623667387124859414094014428139,3712356094365923649803596078690789264339190095754429081607142926240887836505619008859298728588003555004119563166887818227,38182514079275646285350742968228567843610294294449495352810319396669602353740919258116956617038217814040440321012,38182514079275647453497180693995368776563182132871319560754866100590521224309830813042800606976290374902245078005,38182514079275647453497180693995331720379644820773699197593728798380921013531330365025809999025794713639488435190,38182514079275647453497180693995368776563182159837848246134790719426156188059690888699875972979397175459249763319,4660951425692827915692229366238838848096959752740416913184853441976269818571646119433087519741681344490615800,38182514079275646385491438527842962341266126139142094378697683715374760309632425609011841008029884801573877560313,568963797081644050083830304269462876599669236706340949067258694588692614882099171785269001348987761046522,4660951425692828054213660789279599580928763545075766340757634436168654914529759136948705105758613296258331643,4660951425692827915692229730511495459222924167690712629773428509015521031267691245037883219105042971301622780,568963797081644032677274092558452007824335907316945423972760429923298027238628345107322418848746778506237,312791155337426094369593286395728245649646884698029867230668371792619884934741081435804337855274663741063005613437950,568963797081644032677274092558452007824335907316945423972760429923294701978089112304619503532709242844159]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1151194242883155101896561968452245754858990967613314941355172658969257623663245158842676118269179041589371985890811036013685542113698930139751495543044041223603682535421248244857297160085720177436223698763401187627850868179845225617024658629696551938263562910191509421250151187671842992740771340273046238316922750482114371911043352611019182289597594342881098383614430942971786821765801220323539316048142100136589632302745394962326739904622486262142786203285814569267023435274457696045944723567515467273343358149852541901387125685364346248384885031359003325438703973241976531984162288188840989104268337243980275062973093520679087703404133158490136235102335516858919794901530531779558114480452935363068924522812500353859979553215516844337855497132859063659648533065746505393246875926262483699491323599731312224494922163714355883065303934707152810514365744180480578726698401068370636640545012830243742288857658960415078229268752674936600540387566024677805037542385643042225978307433758924336739165322650651840874950688295847823644890487865161978278145311411992748671682073134968525571223103437689938299677118882051464714170820385932528480980197736736210314618457480528492502106303105618023937229215704400592545229779072277716036199972193254028097195818722004646530300685323960390567830858185978353749877721735910624958619963695768069526854723093318549601265924462223632576739406714016845873889965591620117596341115820815085510279059111858733800628457308905301249191726197139592062986080585820690015879984635176995458125815027373410165182512853231407628523954154403892647074634568505910695821114100007092091009030326215490672871539021855728910164011989392834644462118856665590184883505169347812633300032985821137397492193045196260323021545321256556524132244534167122732205645260440423100150734474783612891676187749199084630575365094883760702065721024065373526125734851815167654311319309229259214926504278663689656990284233450801893541007356071289533476776238116419527477700232400739671410002922641166653097411677425265558873734593657328297960393706810904146502272128171665416251409267828716330108923376802203564999620336015192129846610194383008469109311013186676532634561416794261243963287547273444174575629900835515097939219339673088313272427296715464857300975742116701164587989957195904411201434051250564934308475936821924267562912233571381643951873259532302654819123638536083523404458024584710350473523089173619544539719810059024754712636383378825866977702533616321506568818649549025606411931507505799149211746413160625216676596521196383707515436419335115627182830739614288900354107934020643876090511878921324205539573000484079319311009739195390612016190961476868763111927704677191097102415549373386761561934669751661387660403683802892145865616787336088685225500317626491308962013076666835094639120447182272002931815366222309170307978363569686389485929)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [38182514079275647219873598640145828514607682966648435365429065514941930619677409784399976737512705666540785218560,568963797081644046602567649400956381511990207865913318118636440197170781024553029223624543413451417039873,308697109349903941006204450324183959312946497917542892186180109933210406848630724170977787353134491492080075039467611597987492869,38182514079275647453497180693995368776563182132869674056197544894548366255127273462537817871110656795038896468998,568963797081644046602567649396432921459246875208289191043119883933390157819273050092365939318237595546632,312791155337426103939048904245209757453352764469725526522316107459209833658553783844317309526944814936973983797589001,233962301564917944548451073385712038928,69453588510942875082675060126763985865132971084621137784564639203688154767057203985373082420441625618,8478221253777206430990607925630369368302364634353166233467363184449681714424716067946304395916307,13720489607210202478232745793931207600398733811579422837389571035921939247678868048076009889367726874785955154070844787422190024836363297,5797086301293574677170406549403890643119897049254972033655543661081644,2308629783866897832356747002953946180629553,162272925413387919910989627786825264052572550064861772198135431450213270264597881727055629088633911463464188930231077097380373759287181292649,824295518709942892360221434309314258509876912111662179407646012030196764197437670452991390901605524157546,20991059110099217201299768963232485451061036287500041437586758274921196568102884711365887128847574347692751316188174213035146,318455965835806211005500077918673093044886482861567169169211293610816168899727,30411136949495959746353179877709621639386947032865742274245847973164383228897114006533141389203653407654582050845445658358936,38182514079275647887467335039609026782957787820782657288305917416174558343436401537586985227445035272045093565665,29856964829951874696118778789934418,69453588510942876721831593382158969662977400295372910201334102582275935563426709211943897604112364977,69453588510942876721890882551897295855933110471618974409699899113614643712773726330214305187967907282,80118145535006691897681654347044103504926804239259041201994219230578243586941017909666023156790346275768787645910,568963797081644046106458610699727296053398839198561457954252476103375713615511796960431600791338352752120,774433390253065504917227197570532986004228461547968519492670332116356785959616013170160304737258378801835464862663869892685563200471612874929663]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 70547891563648187571146244120119614183796266510883215871378155927978374194832071546345806912369290444575518858608000941792702591072842750854965030157927604951550674804083988230953800128740200415709864973846450322101262484447167513138417853228861083518970897707765648824938721743822295275326948455655967584009384554982078116196860050208188891078918345222412461824867980479778397712880597709437114960403551048846302604648919959368123188229022467262304652068027998139817199895953141076388946761748867100747882048494492451808150435809839050869908121106301307783693407233367526546368542489057137284926014158135297739827195311869265876449236698249466580777779117888812544214060808634339873012106232339914539018702906917678256211946595051844720542142263991573174112856520897740286461312652783044698093932729178859144448882909057248895854355479944632543694081882107118399702804140285929838754425889499498950288490940344208754773295734384874943833176727337938760648992480419148203054024316597942884313109999243913858621363332492039843219782624514739776293293370793460978593214696955475149386559639276339186242661267172114618493055186043290441218040767989977668802116616531203161396819005566325535744695289201336080372864637977221463222236926041348341085045294277045600703889578925099465362997583512963480836580918307333087547502843752717833651423957498113028972720283351861198527748366088206895528582549000556331071208867807834020282567690699811069636529274869909176291829967193535963987916642790295712448255010966192728604286491527068179382153667735308120005211166956304103990547011722875907390862612895183707666072788598779303579819774971283728398754418393243254084095284738739933257592394751297688364199736941406521157833264346502278718802395355514816324561614286520413893708861043634636629444535023325979862979362417066979753101229678357133751588282675944406779537800643170026345896669829998567392407246854963705931143208003867467585422756517549579730511434573067153243227628293216752477334315947103572955346073515350453832374415262735288231094970208459569796045157836415886709264357701248003246662700699085101427987033428219454715387420554048950196433247688053478355784595670797047445168170062193900467835657627392319417387494035700894059570457436659860999391544614017891006982952476170161017922498216361538995843133271638418417131043140902026521344708731967849614858678912586225624285359686568726012653416740892899273605995042739884285126737754613719598423760762910247693532288370910977784862470368265342215560988443581971114855638971706809924735880547908765993976748848248027736663062984016304427869892045734701069932781482517636650142222976162497104962804525472164246691893461467817633780776040933906817668871964715300852231149330389638502549607200416037239116061541642442265120526358913365588924238609392027998470353195333971883625186233323068369215411615917138916003239779510024614898249619827238743807826377514)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1034939117892725418833368918033822918557897768662711952752331368421509577696756846950409680810,4337685633254643532393432204844877228607236085513442612983658480323175384171165530106516771737982467664526145913073285036,568963797081644052570446486313872627512560062461965647490480624698575056768601967210174425256037466617781,8478221253777206430990607925630392407375035863953311936172618102566866848489004371659706291304374,8478221253777206482869083952768347206655437709764414264761518198089084498449343401361278513559531,482184602079651576656630825921912335052504252505580805131483789408811725469676,4660951425692827915692229366238827087631612763168372144959820215676691642446964346453455911345624940294551533,354257435173578326280051109326471215086,308697109349903941006204450324183959312946497917542892186732303560846986252905093973990123428591927484142551045025575743111935983,568963797081644032677274092558452007824335907316945423972760429923294702221527560866341892840416969078768,154208865999145605657357600560555243506,44461290195755197091704409145063411,14766762926548308203449224148400118,69453588510942875082675060126763985865133372868196010198013029320019475263632553631514724991458457599]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1012251198012181553281046603885539722435634781713482855297118083700655280857922478310284028778670495830441692816485442246804402041523482042523652264128347586569055712597058580640417515334413375531992299148851871549805378918888080373738091305752790880303666128308794878942899443944816358691361707139109371419576950231969680560086365470644749612502535665557744106500997645658054633046632622247045937215430302606059178511683399588445675191344365619050182300900383017669231691407418713488562698471874001705781602804195879119180385750512308171420044485748285801305622998548656964653954577609485130399655124614700176244489374976718598930657423519033918006862356886400547174229344720035916645627836076987245041930215283259807377097727163293910334993426548954384462676244754511741169076541878663139278270567297921438501445592899326436144440008206780987474412089624386537984675484279980766034982286624972238569563388440967199309945627212179097587768485345070369077728821336219591410887222817389545225940889774055332784630886957476569223348656141800852377316513443486761435892776940697766960389333042726681012574553757553858262605954815485146996000152672690512070574563325686063585682177715677165692867528792284581115975768840910148468515783910645297802350746142887907658647441901052218478217803693491280954912138118426314225312820601957648987216563386122736324564964772860087612113254827396050744971687237209378458445254901991893644715208020536568741041255374321943332267641621811110685888400824505424128174599273144526602356221189483989659255183085521692707117857859871707257699135469743845807735438899454468632399358178658365856546855035798467708647266042994908788737151644422271608216319645299264954881743885421888287740145372510371718960280304457309153374055154978372022522908705735471405884165524378981308742313086643276574546693703199135210662401276455083157446393528914192658040669839283986119163892314313345750446236723328706649654654498564183532217348427328937089417144756206906023981269236303865533010389832245911569184163019745368569540281542517632041650734249363257631012072854556297808777425040196667991492412140062892891537861355879983016870796634297370324343281811010425266833755828045749231143384620372080972313596928911015118528368152361436718692909996289583916619435961663948352213958976995619695264471099915186679224497409629620556843043256662010730829911855740750106408990092288492737566032303727327613973791174620644573469089891285299821934498546446501272784781959651054461326482433369201342080407442213376340372518681400449451597435097798369054038013843213971239832855733502862579903673005821143200794167873737053791211482398074159003847941980359075847844125860097115329622817495369898772851326981539578295148077416749960605646264633837309904443296486107691448780508939047811942839572652117990561703570905521037293417031356386252)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [46299132343063493416101654247089218646498773835572605124716338007367329156577190052022373528655172885783095916549,285799435537611493009426565084386637832,8478221253777206497690471375144820223684763460017667389787014745850195967316467453686834071189747,38182514103913660370540843816618477543682426583799624106986620372350892534875134212167198422483240359222382278918,1034939117892725394408033194046675948279097245404439237483808982427241723057970328976169744756,96247510111706301878821088601763578568676051444342289162411823574505132525863112578545376404367849849,69453588510942875082675060126763985865132971084621137784564639206347178775034661434975939470867675610,69453588510942876236164370325726701911719560777209671647828921723298100799568918567437206928721295848,8478221253777206430990607925630369368302364634353166456485716168711654049509513185099581904501225,7780116269235571097651343872256317138571199621376391323654374125885480637123826294097463290843938064657660412,434691563368067074002370635118288916863223118201454528355391100237477967549021782415213147031051919656499060343421439]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 3737975759731965911154705126811702651992879664394938050395637974888317075553693119303159238672860106429632110396127955187198512252150564110172990683000369899030048885505299880405808256399215697226072477839048424974791222850704514554466559524977114999583887766458973661734456541231130792928698843752972608930098012735486629509415054194241001021844653105903570354410466221315434475904594606270094181265788427250992124800399693285376837979129463420950804017102801595025671168310349559427520423698367497688474374646862077302532505836532514733888489445436004106747167126499186112318781010249619378322919777813575574473335753974760943686532972153761397302155528960086641033046945671932889634737741819253389840367380150396568313817580840703628231017747441896439953075455180782481756735373358459162618891545015230099951907822598964546210380401783994061805410206157855763361010016318229320277979151763710727199547551892460180957588191138762859804026495827154267224554551781363058069452668301797929590604045359602525188471577755458660085293380707711684974836106192464469193076640202424324523527426226631547387841672684016931687954884709235748274700446165003331927309942866178886987460707611213605221698814081443976775878489520928653616888347820040508744448083695837735007344159039646810239461655206329677055154787323798113698979587403160405834147503931711826064704624955843389172335307563669574576389257129751828940027645011425424040594008701093476031085257690820577044827553246080320047988411671181106558695487587997538537780037853337915413677134326296110205015992061464370797406567745679994451129322973674749831314233232742532571707266835119709380063575410807234765047712275960448580318119065098441061822916999092385088907009625249848160161069232528750021518980666166188362968849786682325761229186611470610587583940203485165349290124283372289907550586343298378872997091523497360538350185427621665988359497859614050716863648991746356862356894769769352600575571866617202540210901494315087821764348728840979537070254374831427175152767694058010983759994686978261737194093700787586520697196353882136263088728168627063169340420618854505914553339984727800826965364491435650463199303009027656151075224553593510338089013500609237172901572372600192484895071632923904909003657381234044094034711490155594632787944064382163372555946256001672163641567411366883621371050439066868898074421289444753759239557639364602032904911862114724110855564726601490953793445982881402561448757683118078431248888600998592043799475534975617338060112757889834346754386825712342502445696238437452443929882016295416903057886378523832380813952771231325468248001744972384620879341458609704105064630825708984438020853271681156129262611130159029832698741854122551864650888588316335165125465516695963843864392157815815229992696362279961256114177999543352686200782360379487921755272351984295294161788601515498278075160082133021209822807561093730340080355938543092439746127170638300892972496210944837650457717272605285902158654376012753)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [126335341539639330372074364507650872592663237964409086606910276175197454077572517879462448]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 49 s21 14848 (Replay.Compact.unpack 49 14848 27950955806140739013210582398298683431262668173533781696704296020573559428749360200330622378060022597526090183907739767485550867399912381153072381978928656208332420528606688932480070072881920259315066373359838795408690903832744949073138388847881077690059515365)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967235110406658242114930976634708416098541081739473874845704 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))) 14896
  rw [show get s22 14896 = 32566525340634699967235110406658242114930976634708416098541081739473874845704 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967235110406658242114930976634708416098541081739473874845704)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b39 : f 39 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967235110406658242114930976634708416098541081739473874845704 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967235110406658242114930976634708416098541081739473874845704 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=72 ∨ z.val=79 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=121 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b39,b48,b49,b56,b60,b61,b63,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b39 b48 b49 b56 b60 b61 b63 b65 b76 b77 b84 b86 b112 b113 b125 b127

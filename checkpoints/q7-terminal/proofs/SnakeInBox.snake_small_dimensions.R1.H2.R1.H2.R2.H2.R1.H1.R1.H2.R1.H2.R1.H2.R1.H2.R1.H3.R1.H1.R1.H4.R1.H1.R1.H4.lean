import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507954179) (leaf 72022507970563))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 11545476112387))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 20342374440963))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 39033266823171)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 13745036271623) (.fork (leaf 13745036271621) (leaf 653673446877058986333161201668)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12, 20, 36, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 653673446877058986333161201670) (leaf 653673446877058986332691415044)) (.fork (leaf 4227337) (leaf 4342025))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (.fork (leaf 42334217805837) (leaf 663578176264681548157429039108)) (.fork (leaf 4243725) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530540958600917659877982214) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)))) (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (leaf 4309263))) (.fork (.fork (leaf 4374799) (leaf 44532435656719)) (.fork (leaf 79720028971023) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 683387633859443150674689409028) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4342037)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 688339999733882083300511727622) (leaf 65426780774423))) (.fork (.fork (leaf 4210967) (leaf 48930482233365)) (.fork (leaf 84114854322197) (leaf 84118612418581)))) (.fork (.fork (.fork (leaf 84118612484121) (leaf 85218258313243)) (.fork (leaf 85218258542619) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 51129505521691) (leaf 51129237069845))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4243741)) (.fork (leaf 34636831121435) (leaf 34636696870927)))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 708149458509379421723259224078) (leaf 4210975))) (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 35736342732817) (leaf 53330676293661)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 713101823203087120943374598160) (leaf 70925010083873)) (.fork (leaf 4227361) (leaf 4292897)))) (.fork (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54429248413699))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724199943) (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638307647527) (leaf 4210983)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4309293) (leaf 4374829))) (.fork (.fork (leaf 61026049810471) (leaf 61026049777679)) (.fork (leaf 61027123585039) (leaf 96214717030447)))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 4374831)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4276531) (leaf 99509359501333))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 4227381)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (leaf 4358453))) (.fork (.fork (leaf 4374837) (leaf 65425170161715)) (.fork (leaf 100609542250547) (leaf 767577834835439090877182820374)))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)) (.fork (leaf 4210999) (.fork (leaf 35737953558581) (leaf 66524279136309)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 66524816023605) (leaf 66524816023577))) (.fork (.fork (leaf 70926620696633) (leaf 34638576115739)) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 70927023349823) (leaf 35738356260897))) (.fork (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 802244386511778662864833232900) (leaf 51132995575877)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4342085)) (.fork (leaf 4391237) (leaf 807196751205662003570263212038))) (.fork (.fork (leaf 807196751205625974773244248070) (leaf 4211015)) (.fork (leaf 50033081294923) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 4243787) (leaf 4309323))) (.fork (.fork (leaf 4391243) (leaf 51132458688581)) (.fork (leaf 51132727140365) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (leaf 4342093)))) (.fork (.fork (.fork (leaf 4391245) (leaf 61029271330891)) (.fork (leaf 61028197556239) (leaf 61029271330831))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)) (.fork (leaf 4211023) (leaf 53331750412365))) (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 62128917192783) (leaf 53331750412305)))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62127843418129))) (.fork (.fork (leaf 62128917192721) (leaf 63227757764691)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 836910939368709852820780105746) (leaf 4211027)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391251) (leaf 64327672045651)) (.fork (leaf 51133264076821) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507588)) (.fork (leaf 53332555800661) (leaf 66528305946709)))) (.fork (.fork (.fork (leaf 4243797) (leaf 4342101)) (.fork (leaf 4391253) (leaf 65427317907539))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 53332690018391) (leaf 66528440164439)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 53332287348821)) (.fork (leaf 66526426882133) (leaf 66526963769431))) (.fork (.fork (leaf 66526963769429) (leaf 66526426865689)) (.fork (leaf 66526963769369) (leaf 52233044189211)))) (.fork (.fork (.fork (leaf 51133398278171) (leaf 51133398212635)) (.fork (leaf 67626206978075) (leaf 52232909840411))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 53332555817045) (leaf 53332555817037)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725718605901)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718491165)) (.fork (leaf 861672761804897222335639683100) (leaf 4391261))) (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 69825498701915) (.fork (leaf 53332690001999) (leaf 69825498701911)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (.fork (leaf 70927023611999) (leaf 53332555800657)) (.fork (leaf 53332555800609) (leaf 53332555735073)))) (.fork (.fork (.fork (leaf 70925010280481) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 124801348558915)) (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (.fork (leaf 55531981545509) (leaf 881482221023039860632889884708)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 57731273482279)) (.fork (leaf 61029808365607) (leaf 65427854876711))) (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 70926621089897) (leaf 67627415068771)))) (.fork (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 67627146567723) (leaf 62129722712109))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792233005) (leaf 69826572574827)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (.fork (leaf 69826438324271) (leaf 62129856946281)) (.fork (leaf 62129856913489) (leaf 62129722695761))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (leaf 4292977))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (leaf 4391281)))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627952005219)) (.fork (leaf 65428660183123) (leaf 65428660183091))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867093)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 65428660084791)) (.fork (leaf 66528440295481) (.fork (leaf 66528306077785) (leaf 66528306077753)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66527500640313) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4358521) (leaf 4391289))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 137997233135739) (.fork (leaf 68727732068411) (leaf 137997098901619)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (.fork (leaf 69827243696219) (leaf 137997233119347)) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 4391295)) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (leaf 4473221))) (.fork (.fork (leaf 4505989) (leaf 4538757)) (.fork (leaf 4571525) (leaf 91818415939715)))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 84122371432583)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 88520954880137))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119310501748873) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 96216999387271)))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 113811198713999)) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 114912857825423) (leaf 4456847)) (.fork (leaf 114910844559503) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 88, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 4424081)) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101716973527189) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 101715631349909) (leaf 119309428072601)))) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4489627) (leaf 4571547)) (.fork (leaf 88521357598865) (leaf 88521223381137)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 100617059377319) (leaf 96218610196615)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 95119232770093))) (.fork (.fork (leaf 95119232573485) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 96218475782191) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371365736244199323451438)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 97318524526761))) (.fork (.fork (leaf 97318524526737) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 133602945179827)))) (.fork (.fork (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4555189) (.fork (leaf 100617327796375) (leaf 1084509830362490931463398277174)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 101717107875993))) (.fork (.fork (leaf 106115288703145) (leaf 101716973658265)) (.fork (leaf 106115288604825) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 117111747289221)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 114912724066501)) (.fork (leaf 119311307448517) (leaf 4587973))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 118210990497927)))) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 119311441666247) (leaf 4587975))) (.fork (.fork (leaf 119311039013061) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424137) (leaf 4456905))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (leaf 4587977)))) (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4489675))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4489677) (leaf 4587981))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143923699357457876775989264462) (leaf 4407759)))) (.fork (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (leaf 114912724066449))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4522453)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 119311441666201)) (.fork (leaf 119311307448473) (leaf 1168690358751333830316596461656))) (.fork (.fork (leaf 4473305) (leaf 139103053717709)) (.fork (leaf 4563499) (leaf 127008962797667)))) (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 127008828350631)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130307900154029) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 4530727))) (.fork (.fork (leaf 134706483716307) (leaf 139104664576181)) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (.fork (leaf 1238016210762704572061983342708) (leaf 4440565)) (.fork (leaf 4497955) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (leaf 4432411))) (.fork (.fork (leaf 1267728283084202655529647472768) (leaf 4489729)) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1957999) (leaf 1974385))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (.fork (leaf 2105473) (leaf 99515533533201)) (.fork (leaf 137998441078801) (leaf 99516070404121))) (.fork (.fork (leaf 118207768354841) (leaf 99517546799151)) (.fork (leaf 138000722780211) (.fork (leaf 138000991215671) (leaf 138003004481621)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 11 42 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (leaf 548875)))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13825064971)) (.fork (leaf 13825564750) (leaf 14362001419))) (.fork (.fork (leaf 14362435670) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 16912449547) (leaf 9866182672)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 42 0 (by decide)),(jointC h 4 0 47 0 (by decide))⟩,⟨(jointC h 4 1 47 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 109960827043856))) (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 138548129792016)) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 13422977096) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 15033589856) (leaf 16912638076)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 47 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 47 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 12080021539)) (.fork (leaf 12214255651) (leaf 548899))) (.fork (.fork (leaf 13825064995) (leaf 15033172003)) (.fork (leaf 15033720928) (leaf 98967723868206)))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677491246)) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 138550143057966)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 0 47 0 (by decide))⟩,⟨(jointC h 16 1 47 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 47 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080144436)) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 138550545711156)) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 138550679928886)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩,⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 42 0 (by decide)),⟨(jointC h 26 0 47 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13825065027)) (.fork (leaf 14227767363) (leaf 14362001475))) (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 112163608428616) (leaf 123158724870216)))) (.fork (.fork (.fork (leaf 138551887888456) (leaf 123158993305676)) (.fork (leaf 117661569302606) (leaf 123159127523406))) (.fork (.fork (leaf 138552290541646) (leaf 117661971955796)) (.fork (leaf 123159530176596) (.fork (leaf 123159664394326) (leaf 138552827412566)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 47 0 (by decide)),(jointC h 32 1 47 0 (by decide))⟩,⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 47 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩,⟨(jointC h 41 0 47 0 (by decide)),⟨(jointC h 42 0 47 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138553498501216) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2465803))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2727947)))) (.fork (.fork (.fork (leaf 2891787) (leaf 2891915)) (.fork (leaf 3022859) (leaf 3022987))) (.fork (.fork (leaf 3088395) (leaf 3121291)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481611)))))) :=
  ⟨⟨⟨⟨(jointC h 47 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 61 0 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3580043)) (.fork (leaf 3743883) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 3793035)) (.fork (leaf 20335165456) (leaf 21543125008)))) (.fork (.fork (.fork (leaf 23690608656) (leaf 24764350480)) (.fork (leaf 25569656848) (leaf 25703874576))) (.fork (.fork (leaf 27448705040) (leaf 28522446864)) (.fork (leaf 29327753232) (.fork (leaf 30669930512) (leaf 30938365968)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩,⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩,⟨(endpointC h 7 0 25 1 (by decide)),⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629779) (leaf 3088531)) (.fork (leaf 3121299) (leaf 3350675))) (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 2236451) (leaf 2236579)))) (.fork (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2891811))) (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481763) (leaf 3579939)) (.fork (leaf 3580067) (leaf 3743907))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 18322145326) (leaf 21543370798)))) (.fork (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 24764596270) (leaf 25569902638))) (.fork (.fork (leaf 26912079918) (leaf 27448950830)) (.fork (leaf 28522692654) (.fork (leaf 30670176302) (leaf 30938611758)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 0 25 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322194484) (leaf 20335460404)) (.fork (leaf 21543419956) (leaf 22348726324))) (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 25569951796) (leaf 26912129076)))) (.fork (.fork (.fork (leaf 27448999988) (leaf 28522741812)) (.fork (leaf 28925394996) (leaf 30670225460))) (.fork (.fork (leaf 30938660916) (leaf 18322210870)) (.fork (leaf 21543436342) (.fork (leaf 22885613622) (leaf 23690919990)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),⟨(endpointC h 26 0 41 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764661814) (leaf 25569968182)) (.fork (leaf 26912145462) (leaf 28522758198))) (.fork (.fork (leaf 29328064566) (leaf 30670241846)) (.fork (leaf 30938677302) (leaf 2236611)))) (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2728003) (leaf 2744387))) (.fork (.fork (leaf 2809923) (leaf 2891843)) (.fork (leaf 2891971) (.fork (leaf 3022915) (leaf 3023043)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩,⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩,⟨(endpointC h 32 1 47 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121219) (leaf 3121347)) (.fork (leaf 3137603) (leaf 3285059))) (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3481795) (leaf 3580099)))) (.fork (.fork (.fork (leaf 3743811) (leaf 3743939)) (.fork (leaf 3776579) (leaf 3776707))) (.fork (.fork (leaf 18322358344) (leaf 21543583816)) (.fork (leaf 24764809288) (.fork (leaf 25570115656) (leaf 28522905672)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 1 61 0 (by decide))⟩,⟨(endpointC h 32 0 62 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 35 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938824776) (leaf 21543616588)) (.fork (leaf 24764842060) (leaf 28522938444))) (.fork (.fork (leaf 18322407502) (leaf 20335673422)) (.fork (leaf 21543632974) (leaf 23691116622)))) (.fork (.fork (.fork (leaf 24764858446) (leaf 25570164814)) (.fork (leaf 27449213006) (leaf 28522954830))) (.fork (.fork (leaf 30938873934) (leaf 18322456660)) (.fork (leaf 21543682132) (.fork (leaf 23691165780) (leaf 24764907604)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩,⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25570213972) (leaf 28523003988)) (.fork (leaf 30670487636) (leaf 30938923092))) (.fork (.fork (leaf 18322473046) (leaf 21543698518)) (.fork (leaf 24764923990) (leaf 25570230358)))) (.fork (.fork (.fork (leaf 27449278550) (leaf 28523020374)) (.fork (leaf 30938939478) (leaf 18322554976))) (.fork (.fork (leaf 20335820896) (leaf 21543780448)) (.fork (leaf 22349086816) (.fork (leaf 24765005920) (leaf 25570312288)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 61 0 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 35 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 11 1 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩,⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 47 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 22 0 (by decide)),(endpointC h 47 0 31 0 (by decide))⟩,⟨(endpointC h 47 0 37 0 (by decide)),⟨(endpointC h 47 0 55 0 (by decide)),(endpointC h 47 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26107183200) (leaf 26912489568)) (.fork (leaf 27449360480) (leaf 28523102304))) (.fork (.fork (leaf 29328408672) (leaf 30670585952)) (.fork (leaf 30939021408) (leaf 18322784380)))) (.fork (.fork (.fork (leaf 20336050300) (leaf 21544009852)) (.fork (leaf 23691493500) (leaf 24765235324))) (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (.fork (leaf 30670815356) (leaf 30939250812)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 1 1 (by decide)),(endpointC h 47 0 7 1 (by decide))⟩,⟨(endpointC h 47 0 11 1 (by decide)),(endpointC h 47 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 25 1 (by decide)),(endpointC h 47 0 35 1 (by decide))⟩,⟨(endpointC h 47 0 37 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507954179) (leaf 72022507970563))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 11545476112387))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 20342374440963))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 39033266823171)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 13745036271623) (.fork (leaf 13745036271621) (leaf 653673446877058986333161201668))))))) (.fork (.fork (.fork (.fork (.fork (leaf 653673446877058986333161201670) (leaf 653673446877058986332691415044)) (.fork (leaf 4227337) (leaf 4342025))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (.fork (leaf 42334217805837) (leaf 663578176264681548157429039108)) (.fork (leaf 4243725) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530540958600917659877982214) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)))) (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (leaf 4309263))) (.fork (.fork (leaf 4374799) (leaf 44532435656719)) (.fork (leaf 79720028971023) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 683387633859443150674689409028) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4342037)))))) (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 688339999733882083300511727622) (leaf 65426780774423))) (.fork (.fork (leaf 4210967) (leaf 48930482233365)) (.fork (leaf 84114854322197) (leaf 84118612418581)))) (.fork (.fork (.fork (leaf 84118612484121) (leaf 85218258313243)) (.fork (leaf 85218258542619) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 51129505521691) (leaf 51129237069845))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4243741)) (.fork (leaf 34636831121435) (leaf 34636696870927)))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 708149458509379421723259224078) (leaf 4210975))) (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 35736342732817) (leaf 53330676293661)))))) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 713101823203087120943374598160) (leaf 70925010083873)) (.fork (leaf 4227361) (leaf 4292897)))) (.fork (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54429248413699))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724199943) (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638307647527) (leaf 4210983)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))))) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4309293) (leaf 4374829))) (.fork (.fork (leaf 61026049810471) (leaf 61026049777679)) (.fork (leaf 61027123585039) (leaf 96214717030447)))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 4374831))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4276531) (leaf 99509359501333))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (leaf 4358453))) (.fork (.fork (leaf 4374837) (leaf 65425170161715)) (.fork (leaf 100609542250547) (leaf 767577834835439090877182820374)))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)) (.fork (leaf 4210999) (.fork (leaf 35737953558581) (leaf 66524279136309)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 66524816023605) (leaf 66524816023577))) (.fork (.fork (leaf 70926620696633) (leaf 34638576115739)) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535)))))) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 70927023349823) (leaf 35738356260897))) (.fork (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 802244386511778662864833232900) (leaf 51132995575877)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4342085)) (.fork (leaf 4391237) (leaf 807196751205662003570263212038))) (.fork (.fork (leaf 807196751205625974773244248070) (leaf 4211015)) (.fork (leaf 50033081294923) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 4243787) (leaf 4309323))) (.fork (.fork (leaf 4391243) (leaf 51132458688581)) (.fork (leaf 51132727140365) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (leaf 4342093)))) (.fork (.fork (.fork (leaf 4391245) (leaf 61029271330891)) (.fork (leaf 61028197556239) (leaf 61029271330831))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))))) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)) (.fork (leaf 4211023) (leaf 53331750412365))) (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 62128917192783) (leaf 53331750412305)))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62127843418129))) (.fork (.fork (leaf 62128917192721) (leaf 63227757764691)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 836910939368709852820780105746) (leaf 4211027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391251) (leaf 64327672045651)) (.fork (leaf 51133264076821) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507588)) (.fork (leaf 53332555800661) (leaf 66528305946709)))) (.fork (.fork (.fork (leaf 4243797) (leaf 4342101)) (.fork (leaf 4391253) (leaf 65427317907539))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 53332690018391) (leaf 66528440164439)))))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 53332287348821)) (.fork (leaf 66526426882133) (leaf 66526963769431))) (.fork (.fork (leaf 66526963769429) (leaf 66526426865689)) (.fork (leaf 66526963769369) (leaf 52233044189211)))) (.fork (.fork (.fork (leaf 51133398278171) (leaf 51133398212635)) (.fork (leaf 67626206978075) (leaf 52232909840411))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 53332555817045) (leaf 53332555817037)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725718605901)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718491165)) (.fork (leaf 861672761804897222335639683100) (leaf 4391261))) (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 69825498701915) (.fork (leaf 53332690001999) (leaf 69825498701911)))))) (.fork (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (.fork (leaf 70927023611999) (leaf 53332555800657)) (.fork (leaf 53332555800609) (leaf 53332555735073)))) (.fork (.fork (.fork (leaf 70925010280481) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 124801348558915)) (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (.fork (leaf 55531981545509) (leaf 881482221023039860632889884708)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 57731273482279)) (.fork (leaf 61029808365607) (leaf 65427854876711))) (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 70926621089897) (leaf 67627415068771)))) (.fork (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 67627146567723) (leaf 62129722712109))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792233005) (leaf 69826572574827))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (.fork (leaf 69826438324271) (leaf 62129856946281)) (.fork (leaf 62129856913489) (leaf 62129722695761))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (leaf 4292977))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (leaf 4391281)))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627952005219)) (.fork (leaf 65428660183123) (leaf 65428660183091))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 65428660084791)) (.fork (leaf 66528440295481) (.fork (leaf 66528306077785) (leaf 66528306077753)))))) (.fork (.fork (.fork (.fork (leaf 66527500640313) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4358521) (leaf 4391289))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 137997233135739) (.fork (leaf 68727732068411) (leaf 137997098901619)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (.fork (leaf 69827243696219) (leaf 137997233119347)) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 4391295)) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (leaf 4473221))) (.fork (.fork (leaf 4505989) (leaf 4538757)) (.fork (leaf 4571525) (leaf 91818415939715)))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 84122371432583))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 88520954880137))))) (.fork (.fork (.fork (.fork (leaf 119310501748873) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 96216999387271)))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 113811198713999)) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 114912857825423) (leaf 4456847)) (.fork (leaf 114910844559503) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 4424081)) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269)))))) (.fork (.fork (.fork (.fork (leaf 101716973527189) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 101715631349909) (leaf 119309428072601)))) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4489627) (leaf 4571547)) (.fork (leaf 88521357598865) (leaf 88521223381137)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 100617059377319) (leaf 96218610196615)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 95119232770093))) (.fork (.fork (leaf 95119232573485) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 96218475782191) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371365736244199323451438)))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 97318524526761))) (.fork (.fork (leaf 97318524526737) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 133602945179827)))) (.fork (.fork (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4555189) (.fork (leaf 100617327796375) (leaf 1084509830362490931463398277174))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 101717107875993))) (.fork (.fork (leaf 106115288703145) (leaf 101716973658265)) (.fork (leaf 106115288604825) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 114912724066501)) (.fork (leaf 119311307448517) (leaf 4587973))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 118210990497927)))) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 119311441666247) (leaf 4587975))) (.fork (.fork (leaf 119311039013061) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424137) (leaf 4456905))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (leaf 4587977)))) (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4489675))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4489677) (leaf 4587981))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143923699357457876775989264462) (leaf 4407759)))) (.fork (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (leaf 114912724066449))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4522453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 119311441666201)) (.fork (leaf 119311307448473) (leaf 1168690358751333830316596461656))) (.fork (.fork (leaf 4473305) (leaf 139103053717709)) (.fork (leaf 4563499) (leaf 127008962797667)))) (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 130307900154029) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 4530727))) (.fork (.fork (leaf 134706483716307) (leaf 139104664576181)) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (.fork (leaf 1238016210762704572061983342708) (leaf 4440565)) (.fork (leaf 4497955) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (leaf 4432411))) (.fork (.fork (leaf 1267728283084202655529647472768) (leaf 4489729)) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1957999) (leaf 1974385))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (.fork (leaf 2105473) (leaf 99515533533201)) (.fork (leaf 137998441078801) (leaf 99516070404121))) (.fork (.fork (leaf 118207768354841) (leaf 99517546799151)) (.fork (leaf 138000722780211) (.fork (leaf 138000991215671) (leaf 138003004481621)))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (leaf 548875)))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13825064971)) (.fork (leaf 13825564750) (leaf 14362001419))) (.fork (.fork (leaf 14362435670) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 16912449547) (leaf 9866182672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 109960827043856))) (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 138548129792016)) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 13422977096) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 15033589856) (leaf 16912638076)))))) (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 12080021539)) (.fork (leaf 12214255651) (leaf 548899))) (.fork (.fork (leaf 13825064995) (leaf 15033172003)) (.fork (leaf 15033720928) (leaf 98967723868206)))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677491246)) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 138550143057966)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080144436)) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 138550545711156)) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 138550679928886)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13825065027)) (.fork (leaf 14227767363) (leaf 14362001475))) (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 112163608428616) (leaf 123158724870216)))) (.fork (.fork (.fork (leaf 138551887888456) (leaf 123158993305676)) (.fork (leaf 117661569302606) (leaf 123159127523406))) (.fork (.fork (leaf 138552290541646) (leaf 117661971955796)) (.fork (leaf 123159530176596) (.fork (leaf 123159664394326) (leaf 138552827412566))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138553498501216) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2465803))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2727947)))) (.fork (.fork (.fork (leaf 2891787) (leaf 2891915)) (.fork (leaf 3022859) (leaf 3022987))) (.fork (.fork (leaf 3088395) (leaf 3121291)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481611)))))) (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3580043)) (.fork (leaf 3743883) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 3793035)) (.fork (leaf 20335165456) (leaf 21543125008)))) (.fork (.fork (.fork (leaf 23690608656) (leaf 24764350480)) (.fork (leaf 25569656848) (leaf 25703874576))) (.fork (.fork (leaf 27448705040) (leaf 28522446864)) (.fork (leaf 29327753232) (.fork (leaf 30669930512) (leaf 30938365968))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629779) (leaf 3088531)) (.fork (leaf 3121299) (leaf 3350675))) (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 2236451) (leaf 2236579)))) (.fork (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2891811))) (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635)))))) (.fork (.fork (.fork (.fork (leaf 3481763) (leaf 3579939)) (.fork (leaf 3580067) (leaf 3743907))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 18322145326) (leaf 21543370798)))) (.fork (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 24764596270) (leaf 25569902638))) (.fork (.fork (leaf 26912079918) (leaf 27448950830)) (.fork (leaf 28522692654) (.fork (leaf 30670176302) (leaf 30938611758))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322194484) (leaf 20335460404)) (.fork (leaf 21543419956) (leaf 22348726324))) (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 25569951796) (leaf 26912129076)))) (.fork (.fork (.fork (leaf 27448999988) (leaf 28522741812)) (.fork (leaf 28925394996) (leaf 30670225460))) (.fork (.fork (leaf 30938660916) (leaf 18322210870)) (.fork (leaf 21543436342) (.fork (leaf 22885613622) (leaf 23690919990)))))) (.fork (.fork (.fork (.fork (leaf 24764661814) (leaf 25569968182)) (.fork (leaf 26912145462) (leaf 28522758198))) (.fork (.fork (leaf 29328064566) (leaf 30670241846)) (.fork (leaf 30938677302) (leaf 2236611)))) (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2728003) (leaf 2744387))) (.fork (.fork (leaf 2809923) (leaf 2891843)) (.fork (leaf 2891971) (.fork (leaf 3022915) (leaf 3023043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3121219) (leaf 3121347)) (.fork (leaf 3137603) (leaf 3285059))) (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3481795) (leaf 3580099)))) (.fork (.fork (.fork (leaf 3743811) (leaf 3743939)) (.fork (leaf 3776579) (leaf 3776707))) (.fork (.fork (leaf 18322358344) (leaf 21543583816)) (.fork (leaf 24764809288) (.fork (leaf 25570115656) (leaf 28522905672)))))) (.fork (.fork (.fork (.fork (leaf 30938824776) (leaf 21543616588)) (.fork (leaf 24764842060) (leaf 28522938444))) (.fork (.fork (leaf 18322407502) (leaf 20335673422)) (.fork (leaf 21543632974) (leaf 23691116622)))) (.fork (.fork (.fork (leaf 24764858446) (leaf 25570164814)) (.fork (leaf 27449213006) (leaf 28522954830))) (.fork (.fork (leaf 30938873934) (leaf 18322456660)) (.fork (leaf 21543682132) (.fork (leaf 23691165780) (leaf 24764907604))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25570213972) (leaf 28523003988)) (.fork (leaf 30670487636) (leaf 30938923092))) (.fork (.fork (leaf 18322473046) (leaf 21543698518)) (.fork (leaf 24764923990) (leaf 25570230358)))) (.fork (.fork (.fork (leaf 27449278550) (leaf 28523020374)) (.fork (leaf 30938939478) (leaf 18322554976))) (.fork (.fork (leaf 20335820896) (leaf 21543780448)) (.fork (leaf 22349086816) (.fork (leaf 24765005920) (leaf 25570312288)))))) (.fork (.fork (.fork (.fork (leaf 26107183200) (leaf 26912489568)) (.fork (leaf 27449360480) (leaf 28523102304))) (.fork (.fork (leaf 29328408672) (leaf 30670585952)) (.fork (leaf 30939021408) (leaf 18322784380)))) (.fork (.fork (.fork (leaf 20336050300) (leaf 21544009852)) (.fork (leaf 23691493500) (leaf 24765235324))) (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (.fork (leaf 30670815356) (leaf 30939250812))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [31584645172782617628673,43893531317140859200334999466348547,62721974620447916003340,29856974738307892275596510602104846,244597423605448176702958263867608043542,249914984625695158228834904699001540636,1644360053834124907879560590187592116539421,3644649027684030516660369002526,180786690887054981592196098807461842979,2795589178279578608743152335584827031729545696354209435687,43567507215594198805125342282715177,42512821916204311943080085215842347,65041907921175605201674990179909239969990794612787,3763488851832612090560235606069,180786690887057399296261375476134842424,4536095224758256227553485590585,29856974738307891843248747082846273,25151990491887668129870123727786052,24502874215652748996693369538678858,13470597561010530488816491844017154292746227788,22068687851214777970012097658523728,204715716399240931661029344854877540434,43567269502090665129625028923592789,244597423595527730689204753130610757723,180786691055414826934773596026428461148,3169205089899514502266808701021,139864739934,140940972128,145237708897,3644650234838908657026756776034,281815159004971260743622292214492958820,3644650234838908665822849798245,337644682622678749505226878858565652584,271179793743935201530920368754601496681,233962301564954217193286210091148644458,42269670743487100654289191162679404,29856974738307892383682901658996845,146314006640,139865002097,149533528178,29856826167367962444069992996016244,140938743926,3347527697054309484932488564855,146311647352,146312695929,125909635194,281811264772426257750606996552715341948,142013272190,3644632100508856551023087980673,142011240578,42918648374063510722972253082226820,3288099320137791868688260272261,3288099321908733349556975440006,3268289863133344097525284802697,47868906886961167018766050741913423851651367800976,304675872088281061843701905,233962301564917945434128989302559871122,212692057929625910616795628322530791578,2206991148294064896001969964121238533673771585601999573148,3169281252668872079474821173409,25962752021863400093065534578921636,212692057335377215059369014069516308646,265862476112590165051119559366939250857,265862232723678548598829126245079847083,3169205088866370713557492830432,34401264525765547754731697400451307,26936109646286007343011323707789550,43162096766047774152942870219264239,24990355211791360284353322327609597,244597423605431251298635693903765213439,220668398865760987745790957904384790785,43242750948432238402841872903016707,271179793743935201531046476141237637396,30830530399284353119650688324735253,3208861485626584720714412200214,3723878398533908730527130325275,265862476172014914599720371986606067996,29856945013238511299349896722157853,25962722349988821341376621411569952,244597423605431250413191978365706735908,265862395022569459364472591800288678181,265862475835286759219624245176182509863,265862232723678548598829143839681810729,25962752089563983969351706162401580,25962752089568706389893164498194734,14693167807874585125469303412777621206695201279941674740467865395233759427617474646320,2911758289621937579575088451889,25962682735907564155164629111148851,2221506200552036980309000792616955120718132,180786691213871151963536491380830638389,25962603507745050016945417319125303,289791500822561956476607493682885169464,311059879228909325849004238567654428985,244597423595537402833829644264231375162,244597423605431251003163465779297947964,25962752089563983807211123655053630,122047429718497046194311240301905140033911867412804,42594189297145527381072347183255878,244591987919657472650655796081387278663,2504646385162247045344412018594736892186954,249914984625687903935524994637622907212,244587769029903480873579303445681705295,1916619174338915858696245878534242788872529,29856974723800339286011030179058002,244588337076025290608459886472533021011,212692057454238801643915383324452229461,7508713778794783159808289807333863532786439442770446073493231964164438,113278777098418822272698911679437475072252835991898,200727545010123037155373195676716568923,206045106198739534249954757431967027549,212692057454248473050364196373801210207,23447356888771741744569669006987618,41945152189828673927506035142103395,220668399459952862018772237913366630757,220668399459952862018772224714126823783,2733473160643470340087429075304,999813279286761791826310117152228161210990778504024427,2693952182760441666778899550574,3268289863133308068728265838959,34400779250852148744550678072136049,7400873992126180600629621746985785010091890865080283783568817523167606,30830530399284353119650679734309240,2911758290802529200292499755385,30506011848043777671793419247849850,2674044785497858175912212894075,904031575804392245143645056591249485087655456158093693,253903155380969617994779963607809233278,24502874109260193320881697697501568,233962301564917944991317048545599984002,265862475864968302991017218532130722180,24502874146735860711267074377716101,13964592833781219343680503860717639639696433088872635322083745234458780417413025567113,22392612138036380899976930207601034,1481023850745307100354381416260042962178443,1101580559825538042718301262144090851154053824177017230,265862475865002157194043504385235358096,25962752089563983933327306921513363,13600209024001210317607030849152614428658787255815975653114959307558395126860665524631,1644360053834124834132871930343372253204888,30506011845625926320801136804270489,281815158995077412869076046160164295066,206045106109543777467506061348937240988,25962752096817538833002882751959455,34401264537855543892709526683783586,42837340469862738669863241236418984,43486615319706200879726026239840683,7387394023613738184556938345651601838767080581059743118599948235870640,45434994447018386152554990564086194,138791063987,138791326132,138792374709,138790015414,138790277559,138790801849,138791850426,138791981499,138792112572,138792243645,138793685438,41944676733798531495709248820711871,41944914447302065171209562179834304,139867361729,139863953859,139865526724,139865723333,139865788870,139866051015,139866575304,42269195287456958222492404841288137,42269433000960491897992718200410570,42269928198736575439057253054943691,145237447116,145236398541,145237971406,145238757839,7293034205457578041450953686637706487397342287390121493644403082170832,146310074833,146313744850,7346954098791879321040287716811745748744616576235202638606610302669267,140937695700,142011306453,142014452182,42918707850803954107855503203832279,143087669720,143085048281,143084786138,143085179355,143085572572,143086752221,143087014366,143087276511,43242988661935772078342186262139360,144159773153,144159969762,144158790115,144158724580,144159707621,144160362982,147384472039,147386438120,147384996329,147386044906,147386569195,147383816684,147383882221,148457951726,148458738159,148459786736,148457558513,7454793885460481880218955777159824271439165153925364928531024743666162,149531955699,149531693556,149531300341,150605697526,150605435383,150606221816,150605042169,7562633672129084439397623837507902794133713731615527218455439184663034,7562633676950217343222273943717229438145722019806256839727121702490619,42269848960903835281478738002481660,42270086674409139736314939791774205,41945587930209488362755018442871294,8762595218031459531729805416698367]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 304881726772144124530276577970083892518317141797153536504740592199191155465974628331855288730731679106436138409704810765472039556557835898271322085255180208972061520685531224593042069865650342524928915563870253789921844151970407064252755064894518616895768675626296032053853612694586355743661231184112948219355323985301496384658636421517306102386176642372918615822052046257061020866409506702978175056271972226733074304661491054893779647940053083768918038165604855593174335821624855467974282607289786662056247706464602045955187594408694420042158266219463548486657993803451553014719412860958881362353416153558008386836542342747159355761872038764820981558803699237458846277958261089354525603197036227474326459777204864412081240063766163764881370648963150435902399214315470239961690290237934737490012712951271425180091307302045594473220692963565470705661277322366052767330932389453827324828904102247779552163009792464513560835035220118156555939630340890114665397479364636085327182849235252590492183689162051376796138595682143220752048329534774944486092698448177836496999738234877571266698497054330547590512414908903606370884836335050793827864569617425988989994561691600560306978413890636896397236750945415285524706207843616554797203376569317059875633349025291574780029453418313749264383580476865033996614624168933370938909108025027920105197623441423547072412710861709880951487777617685092395623472214763978783514896485739128435172395085588578807721565455835703388124854580449533466587311441104490505492028124654669565575801977978797013467183842950259949070821625040874269348519100942405606075850963404009501514547993094548535845596945336829943407508919137791461634401193957439764874216466197851363886524426306382277478681569441857190770837586488232516044572485983686437100423220980045221428048095385870369953012298293520051935198036775794461245343720517759103415855680565988147075395484626669565184178145161211803213661701106800072579593132492184364008855361528819348713981452664812715284808933352585555453294710370314429972781344077771722425288202462985320772683017141479657987939447022331854695076157846008104889150086582070547458004204550553021187680903854737252522345810968607534667400308901044355106079562720120496051917567739470150793599640361527030921551055033207816844265680633356017156779828188509218200355521526141898996188900250984578992073358085747638327056763040543516484911545897039793217838426165391903369859423504599681619032121022629314131623310152060480407000472913520056000104909262677020962233410676277694210191682435730110249857477723141967087878407539741318239093814796435440724171475215393685521541386362406196248045708806271677918262229407831672469612420700724437742902444691234292148103872678472018005110663427371856028814926449581638851865793287310552517669601068710055202695689887528944049843427321209790499088324922986900306372711047285296473048735455292338476937587921011672673377108270121910155291302383421145735533001374577310190500845561075891686157586089458109390391976351413881971393138029873974279877425555066085074131397017854142940047345372440255958082244775832861503704106784008282714809666688761872698697191355938991569294059489272494266784967340236697206536219094997899107081779176335344860885601459719912300190272741496652377133440230087516567829433708701935297129511972546408720009510679250742972508676804460060875339601267135356439127186234499769426454544754349740772330791173796786605344361897097008190782918038825526668359969501479573401783929805570403929080010184546930842168969067867999803620339344349658440199521129992449677317750322502610271420381323987900674555953994991382329575327736950373041791282326328253911717901732304081811273157530010565891271944186681063212512132108891036220164634771300025277586884525044544962855364275322718188137237733061737794934106968585970786140292791795051444403143663210917108478580338221067724243585845715915943807656599709179418250158)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [42269611266746657269405941041074688,43567685481380364176538565123379713,42270799756893072633023721590886914,44217594224227918884573400583508483,44542112777886345611356556604084740,44866631331544772338139712624660997,45191149885203199064922868645237254,45515668438861625791706024665813511,148889438561396113901364264429764612616,43893095480028267547037878207058441,44542132587345121000604190248210954,45435014256477161523720047385776651,37191878787283050467852,25963197756440607443559670334099981,26286993318058866233089087030530574,26936753373896771997326899487871503,3644646608061341711345616720401,26936753373896771997313700248064530,3169281252668908119266956415507,3169281252668872081673844429332,2614616411533125878225601499669,2614616411533125878225601434134,2852329912262680086762054226456,2733434475017242671953838477849,3723878398533908730527935631898,3723878398533872701730916667931,3723878398533908756916214698524,5070913132336810622118589895197,3763492480381300689683561189919,3644650234838872628229737812512,2674044787859293618926168248865,2674044787859041417347035501090,3307908778618033211142551573029,3307908780684086572792720855590,4674761435005335321266385850919,3723878398533908756920509665833,3347527697054273456135469601323,5031297842006212819711761977900,3446541139975180761164048896557,4575694797429831507103957062190,3288099321908733349558586053168,4555904683533645479585176228404,4952064843050818288247933375031,3169281252668908119269104423481,3644650234838908665829292249659,3307908780684086572792722690621,2674006099871630507778622296638,4555904683533591429792578015807,4555904683533645479586786841152,28559851264043388645279596993843780,29856826167367962444069992995918405,28559851265248772635984480359682630,25962603507745050016945417319617095,26936159182022499016046890506031688,29856974723800339592255804840251977,29856974723799454148540266781774410,3169272794910591342927906902603,29856974740725743464459209144701516,305742966938750860027394045238614331981,25962722379003041012127721604518478,25962722369331634563314672255537743,41216391921713714539212265485668944,34401264525766285732600836907078225,30506011848043778176238358955201106,29858083935000943687647064321692243,30506011840789484866328297576567381,233962301555043439782256570371100021334,244597423605431251003163463579737821783,26936753373896771997313703469290078,22392701337419202919728546404504159,50359886846462587669141394281855235700730625287117207164145443816136446569,265862394982955378107340423002442961514,281815158995077412869040008558193939052,28559851377683448706738262461387373,303081509150559687834363741892660957810,29856974740727514964384231824331381,252563705030931376126233574522846286455,7293034206864163760654480469494749293533155137011717726917179532022393,59744536211108881148177948436301057770165952142899116513788194684327596666,269077612980000162893588917284114676515203011774637294870966674492316760049219179893756541,29856974740725743986936152702030463,29856974723800339718400574065513089,30506011840787713996911619969028738,30506011840787714159041206554366595,2308629782568823610469485178274284269998724,37321812696675042520708286523019912,303081428020921273522829946884962128521,37321812696675042628810070742700683,212690516020836410021178806148493480589,30506011840787713996916018015605390,2874788520043643710325391624171279861748367,30506011845625926573037897893188240,495762823700313706973172042423960369348800090736676410523539484625281981256337,25962752094399687247816819930993298,60627959755020421692073152756472445475189728005156633585035984268659430035,233962301564954217193286221088143970965,1677031144686099795064038543006562897466007,25962752094399687139712835882324632,350926170773647339050603343604129010329,3644650234838800511252675728028,26773880095735248403402004212552350,1682430130573670772980283808058022602181845823639221570250586343613440163642249889,1704662211154934001914124006435258745080130992294022866465300931940769093922493090,1689840825720557074039751077012717463537636143098779463971108974650686537152762532,233962301564917945138872997732151693991,25962752096817538851017283140588200,212686865177187307444816908431369081513,8141604095638547892120304075643675190909192072249525736112,3211666673355196804509224523548354820213674674,7562633672129084439397623837507907446756267050081080523774302151414452,200727544564406592507241439458740343478,28559851265248772599960081387229880,26286993318060046824709804441834171,265862475865002155865607695309296112316,204715715834739065411426189423200572093,36997412994932088985341109347816127,3288099320875715681430851162816,43486476661956663344217073532375745,32453885830526723783090145503744707,34238985495089327422093531833012933,1704662213363816393388942469573948454660744900359791590387506187008541023215719113,281815159004974888111430989679873495754,265862476172013705378482625205320028880,37322139518890485843187749662102227,751327671079381300143742187551609514912241527158018772,29856974723799896564089489206973142,281815159173344405303593612030386639575,303082807254484882779267842521732223705,253903155390880393044860577660962050778,29856974740725743986881163159966429,3666789717468756055520180534594975302442822852179804280407148453794531,4575714142308980684023291908838,353595011675925481313622101479824364263,47489730822237565450709589855320293242477733425583309436134607643176473326,37321971167507623768772758745551600,16414829489969283978913743081716961676645405427,29856905399157254167244872430818036,212690516020829156466243086382749717237,30506011840789780032247875438809847,233962301564946960096377471987784618747,233962301564917944548577176378059789052,233962301564946960096413500785340453629,45191318289781158529746954191278847,4555925234239507208155616023297,36997412993724048717548217946084099,303082807244587407094082820692123063044,3723878398533350242383841366790,25962752021863252519134941309997833,212690516020836418285482280756957942538,134470283546630348015702813886870229444198434116366,1677031148742631301095789977472634523882256,29856974723799896564157659196330770,200727545010072261828227523482348884760,26449272401930183902095358774317849,99064255258,903427000991965405350295623411350709269442122157391359770659033884,99062616861,446096283949101959950209824,353583896776798888393265819896591225634,52093929536524157817640,7293325465790241560891628649465376984716083991096599863965688918348585,1734307703190102025702539698057696299393637502881017776953112633365647152716878634,7293034205457578041450953686637711140019895605855674798963266048922412,2337505251030925999026462626607,28559851247114885305742838762869554,265862476172049973448723401007897776947,7562633676950217343222274077516254781581692961372426124525010125493045,4282233123276535247531950838859133605558686518,236968727547448260767086522290024252662352056466834517009813836603,28559851264039846780347651235779389,180791640716103037802978328794078909251,3971604240612295381216374362949,3644641772358171363418626855751,2308629782487614741473922008970908514128713,121319087369427989526499044688662689905019254313803,273056198871284791723685200355770166767086183593580323363023966076908393645223781015491407,7562633673535670158601150620364945600269526581237123451728215634514769,35537218114064400044272287634527059,29856945013239396436858044321010516,273056198871278456803962379007405466452854094718714228394730985618305735596758669653709654,25962752096817538851017280993006424,212686865177196978851373818865549480793,200727545634048443732645679314963469147,993845963730354090201080174089524756296421469681980252,265862394982954168886535065768265519965,25962752096817538850997489246409567,30506011840789780536655439535543136,281815159173355285635898075109173498722,281811264772427466086040704641112740708,29856945013238510993142506262532965,354244615769565360657607717522465985383,134472423808343525672186717381100637300792832267112,29856974738307892383735682780533610,2236776915474017859524653764859100256778583817535342378963686027071985970087190230156668244844,148890818171323721788039230280485049199,33103021951285464729818228757009269,41965017434389698994899431035885241410077246356048445281603365106438443896,30830530399283615249872344632398713,3723869935610413561348873786235,212690515951494842859704873955001111420,29856964829951874786206165037912957,353584464694173729691511836379152716671,3763488853013491957046961410944,16415090826825700055800632573809323406120719233,353584464743682867896637870471059149698,27098388727737259745465289083917188,3644650234838872628229469377414,22068856289649154070303106226590602,25962742186043669632272908510729099,252563705030939839788697532302248219532,25962752089563983933305310782460813,25962682755250377395114879172907919,37321961263987309521768161523143569,200727545178490136053102600837240394642,1644393284615317533877053723827617458754451,32453885800303577860326058170487703,350936555684355638941192705867319153561,697754600885477211883748728502318361967122274891102690549785203611,281815159173344405303521543444453659548,25962742176372263093350481607529373,29856964820279139559226904380085150,29856974740725743986942745207378847,41216391921714895004714603023602592,180789044280397931634582743388680098722,29856964829951874786153388748280739,25962742176372263093370273354126244,212690516010915964745421141548668556198,25962752079892577412450068075025319,25962752096817538760938691644265385,4555904683533627465186666746795,923173055679819877856155253602038915329234952544994318130842342317,303082807254493345260005092149665469358,212690516010925636152086164764332397487,29856826167367962137818615895331761,2308629782568744379888528384419723834823602,25962742176372263003291684005385139,353583896776796470836774495817057768373,212690515951494842859830994535776785334,206045106079863439670147300489048036279,265862476172014913714006429475520648121,212686864563100137711684613937781183418,25962128092829455029901055595910088,233962301564917944991317048532981879754,220660610242190476886619678899851105227,87784483649543438930498940080113952289433718118266147656078286,105262288946663110514090840460802215974750161441340379671892943,318452982987148985204094912083050910086335838409623283864786774905848596730838,699384435884135856123079444774238922083511614820685462563445969880,29856964820279730161315023364264922,2308629783948037364619671061099467362276315,253903155390880393044860584262595711965,271179956003212031039719917882912281569,271180037271499730046202059476307809250,2308629782568754283408842757536114598482915,29857420400348812579478538015904740,29858074087093430806254038289912806,22068687851210498055109441380160488,30506011848043777960050183677711337,26449272401929003310474641363014634,3723877189607710771739761480683,154206999769849879935613096073354286060,233962301555043439782094429789128496109,253903155390880393487528392241174221806,253903155390880393487528398838243988463,271179956122074826697839982942993781745,233962301564954213651349202946281673714,2308629781919647840565619933301245562065907,202658907004096319910246498454679806461451639722721876062988232359531569910773,281815158975264327168581900466495165431,697754599904587277913628994788506079185279524924720415698985423865,3169272790188170816862733472763,289792230989302851790598324310127547388,212690516020814649356425727430185980925,25962603507745050016945417319388158,281811021314183953288591506789509633023]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 33641527352903345775306155210673685467779452687224692053452722951900697395712494190736106964521145793971797979331552374607855323716198274334744264701879590434354346689885873661718528731691917910338158707922196972091018218655805512475009896702280625841960857063658457312664535849990187276383355269761718655164733840208734803337090006675369375571241574944763560824098779496587987960828521445820204099815028778369409308113083378955188197346920745361922091959675490402835033285628113153056611348245383041178623083102568256368152994080953923514214803166952823761375771040253763200429702586589551671764832533927934835005156379058278499449923695647392590829939587715072667201071528395297916185530081012093815615544008593909919457273610876314539658672672069103168773871820367223902957729101585910221850874413870645420476513026531388232794791126021394333141250480868329729559952375890028903032704901789310842359574435554065308344657565569671316909859645109899922013280518720321507597099827093842786379411933459838796666023696694701274860906396333745838534140904216105815640420278367405938112172885224805622004630835574808012338826914398603192512549324100905818655739139813369292094292611725307749781516253260769184791471576776737189006109750751285455396484033567097742720954268322582793778960835724795652555051023479082449173204904044539393284872226194965385038910285300230426631622676363953401247164766999705736754959184877255648475649996925857613400518845675199407787321696997805745647602289095070719671853571983056905486429468564225322282756665933880296848150379273530679364075773986509443728516133411389514939384225857165382544521010286692747985856969838903790481974634428019220476796544067080604398581171084572344667812657547914292946579880364738697355493496200880411251097333290224816152119062724019195048603885128271931212422958710466224926217073634307507766211962078339699764578217460992666672593824079291290300757140149529023430633379559361892853495500453392396957323068525196711307429424560178800044125030032505317647825978402523212300757868955337565153870621897313629655423345069101450804263969247773480677548075879216429353744731114255860813634678952072092052746834963932229769999172209814237355991788782012196810075485188210166164554570645362712631349635030130546806452536888517058757096500016940023421090769451139384107856576265076928504729646833977479479652039988611397356244970384215761001987664224779045466920750925263114180650206098006281017290539068209900561082652555681861880750952718548992840678049559664411834431964443422619154105843463916629859908666044695995368087208568837015011986491252878254999706562751232082258949514079662680208351666423785408229094090764170771986430932116608336372505086159624726685070677334978127963997955914169063515798570284974448912304225851574943484862900162780214296094865976448275327646787464585626583379060507494611470895316639879402533118604467749915934588319450668511272207606755557231185712409036061259650382440330034011698729532410824107636737593467325507108750555637507103361315818513323617656153309161028707329245469709657868400773917307474031314748257477329719533649118335083044858071539214592115728916482134099388728498074512878713711757348500828517028842180987146383521419721701637779160649916930544978002018678872585640601096707196293717889425181159312504112511040208254756266302408251863825459990685233564446437884346686231546299680206397720773483504146603426739563221445052447101609912007770739859264824998396204353788245870551613620713321500867882448833194841626393797972122303528906131053979158449954820330103726611861170626394425536355861553788995291031624076626245971559423043956594337728281378529000938795429107585348187179191954127545461067752161394817444913049928839911119040186172322762702675939282884322981077188405864564765989210692455103990917608058197907194494433719945162899258505822412558061796657984781882593294220882525062888882213991404339198987695046283501994726973293979319141770496657998936854639970650666350639378584705317946664991662499849174060752150643817443606449126861544135249516180792131167812144638582304943112338)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3169243775968373949579543352323,34401264523347253393620483181908997,271180036964461581656322212317681587231,3644646608061341673967591003168,13738239170499229752547090527140335941158605857,3050580465614582504431130121251,2308629783948027463517798767140080752792613,281811264673383800019751104884013012006,204715715834678618530095582415434683431,30506011840787713996911622384948275,10691910169163352806344408622477431478374183553507003208757,265862394982954168886372903193915429956,30994037522090575153807239197201478,265862394705648344612942549387177366602,14693167807874585125469303412777621207791639729271636633821388918756847627743599694923,281815158995077412426246040418568639565,265862475835275876673440246468148991055,271180036974392908297564157524103140445,5689293989037608750541672766158916279066800391917235606628,212690516010925636151978058582066205798,212690516010915964745421159140854600807,281815159173344404860799685675424420974,25962762000337853134059480454009967,30505982130228837633523022038733936,30505942506474107620828778805761139,180786691055414826935007816193742738548,2814896166956965548166833973446692259828853,37321971167507623768772767603922038,200727545178482882498184913062997464183,29856974740725743986883362989511800,26936109651121710621469832621757563,36997412994931793837440328041501821,22068687892318255800852101250421886,57095425069363890417187344412913555579270639580091127578867633221383820417,54455112777958980424834,27422946905149826026989546490664068,484814970777868088527393925,21905774902143333542426947486848134,21905774902142890622410794853307527,21905774882800077508576728058008712,23853123972658047144816119916893321,23853123972656866553195402505589898,21905457970150020451226353882207371,3288105366537777359709937374350,3169277632975053047279622984847,3644649027684030461684249826449,3644650234838854561045811729554,25963197755239945819331059543708819,3644646608061449760358647895188,3644646608061449813135206028437,3169280050826692261144004301975,3644650234838854558846250685592,3644649025913052998207131882649,29856974723800044120025480812860571,3723874771756197649870732563612,32453915507237153225034192329905309,3644649025913053013605127525534,5437272044353652465894066197663,5546266388730122256313482351776,5159845313771883211573554451617,5397655544949697129464526443682,5556111869978225804651614344355,5516497788721093635854842369188,5120233650661538181613068162213,5159874335076400882013458011302,5358043881839388128300522247335,5437269626206829298261298418856,5476883707463961467058070394025,5159816296010221388152397010090,24502874092334789106400322591855790,211707483299573001184392052985558630297074890163867128441264760789212220265647,281815159173355285193176217340144260272,32453905642403350847580440816522417,34400779244806634040597222914266290,2693952182761000181303219721396,29856974740725743968868964479964341,29856964829951874786153388479780022,24502874146737336648951355551454391,3723877189607836898917606003896,29856905399157844589160423312757945,29856964820279730161315023095764154,18174980293139174060225129935279291,1704664928345295159779967755593753365815255366499095936968905309217767787890906300,1704664928345025520816165192098554166211102820906029067412178139285243373727159485,1689843540922891723527672669719369814716125933193434007011329915876668378780701886,2003795266946496588842850655980383863051455,265862476172011286936547585587996529856,2003795266946496588841817638312256127669441,16414829489969284127477428128339126327112668354,32846388303222676134471303178492222483186396660640854937625610133012831524489123861699,993848156205877428237179536917616913653569662451258564,33330632665847014840803922874354608432739832685378939921152196186714331741929331758277,34059074200407189330113703955576391556483155906233557168767977322485865102732910138567,122047519106602082881585457265569086092315010897096,447606166683197760683615782468577704922341420401486074406953391305,10715879351750908034457715531874454239253182929050008982731,10421640207904657373652912902661594875998385017590757364940,27422946905149825990960749471700173,26773830569670458164952863059580111,8762595218031459423623622881809616,3644641772358171295239509677265,42269294315407874408901713030386898,25070162573062017562032393817728289634545374062718312985703973041789637844,3169280052007283877461758481621,273056198871284792055373424201724488160871912492032860568857636639728198653618743531541718,41965017434389698994899431035885241410077246356043609283158967218520298711,750420791603067333536466870931613977264324207264172722357197542616,233962301564937288689874613543615075545,350923899094260177253269396172833101018,32846388295982357570599710386281372973183934674654536829392765792634841417967264339163,43893095500582367861899587016168668,60668532072385669860291103273537540895378305117200869914416354,3644649025912530536666133599460,26773880087272767395863820668867813,233962301564937288689856594746522211559,388070205934956382462776554,33103021952493062383989320865027308,28559851264042208053654481267594479,489427240641403954365873738621843781872890903910444945930852393055482660951280,29856905399157844589200000361731315,30506011840789337598651277476893941,269077612980000163666719321023637044092537471856161285021235435050860886790492180500976889,271180036964489387983281088936362644730,44542201954304300019425623144568059,5279133646005376947520297604350,416359259698674223012291819686494040678460686224481218873460528383,3495972896744041673226151105794,244591987919674398055284643804702348565,43893184654028370315877685861258527,180786691213895330479694563797010486566,1481023850745346749501718801246537436632361,99063207210,101210690859,3179184781248341409571515667759,68035213475583101441328,20563203692226875912161273101371715710134261046,417058068696009629612639291075017740298863854822802339856375191484648713721177,2308595886605814757216916190020372488525146,3416539699421006544145617643392567190408423372396571258589366248495582061578687845,229287383002903366335352398067986847207932911793634564845753797855373279778776792896312693,92608436527763298713849166301662678601050963254771135368140159,11304740787080480800030411021600343652778039841693220476288,303082807244580152652856726250561213825,381802056689043788538808180848003045578255942483419180503210923394,27988434022646317609152792042210250116182881527947901747527532286659086222445686920579,150115468497374211820459104722206737724777656540696255147444576038789417490474426030732217966008735110,94768240010,381802056787105552991293862712486966387278904708666987825299985803,11304357639443409356067321682775713128007692616643533772175,200727545178486509718365614718744728976,306421454292936783960580172492395779473,3416539698758196217486511621232816620869624583260393958020234535042648955653559789,8458985135139418155985136039208649263127486030203239970208387401487770420803885764176619350367354946563708398,27988293214942677018688098989013499108005969452249633415521897897263672828013450892799]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 258903071136186308936714415741249937352982346066950612570204023704011625895814957979591191527797903051184573567111241832253696686565078510073402825542425378972335387955483223631504518612621946405363564799712242414262060861530675624997248297427314300932152763872162059437987093784583826638829459594735997450182636150728522746538675266502464853699041766852831605781654526104653888786260540279092014320261271233369789356960826550078805539237921709081896836930493035881700418047489811973862862517821201103895612821300237791393862134135817809175351532154421770668364552018058253324040476848728982560361594119080939301123839061971298273560404896863526318954721026026792923001372651309475661783027601375107650882426942739513004610825746369743953701361746436266925878184799131656341129275877962304825978659619827955338087995384308538949742607637059482767968614642151404048859483583588895844792136596898503358356746732191460006939913554094634417446775286628718552328842520337412623340547173690675518980744091552553104858921920571934297789062829888670831886318645734747158412310101051338341609300747030646495851162498398469223975394183734846816822249497792657689012902952613873882443997948452672868936900477734890985619746772879896504272557654140151622532779763011437781139150813325451044817724490737756873990137454213905302261914210879065194067473752281730335530703600671864650806884481576796038761297619167436489022944928416195793614375683343433697872171040420089819477476001830514778526037612397597370225187249765000817067666618024557710384209836383926624959246310719731352992624795453912723825140960875351843899724895971748494763627484125980002822815927852977186030669253680919753031840697649215242570132865487591337581714987224615902913099511029411611163610077890317888159269459170700317684572273535781710380165834702074618786035490086943138173508003385245762699682469079700078721127037880079181145133955330331346799061407547277032109677920139336140945496362628540565142665296476919497571757496572299845110861586481308449151033615778599259923369753974897128441295612458269756234402928074358777588093890552908800916728779380631108373073252832117685276434452606533419303375946960677332858050527857217030902803584427557248638422881545693707317604741622063094374827422631964584474958725584945362576752867783649196257123684556075900699268898186769571230231916361999464920850340338829050956213498891666781533800044402669436320483508900220013073602053478230645615037550752384604067594082233323796638206958821207891785108867586561503021392290465491963522696448529270520789970244215462283914867740225889892930650680876295971110893816329277646162592878539157035983878130933234295388246305603290860324625938422037843882928394766831698818823720120727264480546330271737243207496627936118013589999248592329395199590479507221365534354706641653224456073521166354983006431467748073470019253934361487165857984407224485959611888951710420168984240654423807931873439112312833453380359999006087910609167422485442774725621576277697580747853394195186663977966005494742124884035959018728664321250512132222476785423489136945852834280546919706837114798335135975310682336409462063505218796532422006110012571841028866883237692212799549323140216242935891371675991922834012083030883089805188785153719906520099563054989811344364278405492667177627338598678747670830906156830311606784200853915795082532370887902167431784728176260948555552164279533323726337167969577434031758908500375682977837116016342442554512393090)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [50910300910254023302758344791692993754247736180092473141316222294208026175,9991675835614252638611677436961386096025933430,3416539699089682213759487538255858831685503744366123308767228573762903382632437376,59744536242377284215135976511960616410622648078370925296536627051178137217,6214684069854398858321327164308042916964214028659621878813747049830021,6214636336562086210569302057832015023037386545427375295512868856010381,46606696265406812718268294735677102759116949930009817385277072,3416539699089682213760893682616349146497271003236547271026099625597313915269944982,381802056787093571600692530883197075875792205521353088462799246999,2177945404801116451703865372547618703939224,187094868518552987273911242206696292330625631655577,2901987844824228598669608341387099362367131,269076155919030971331823206034442143920882772124810348216723700378789813799073873215887006,381802056689043798769498135243514561732568367359096235760570078879,50825227567275424678089929437257788969165588387043593787020960,381802056689025829606688658712944158699031524797673648404122834593,381802056689025838375876975777552756649659116957067684005549446818,50799980834829155686653109199732075565963285133634276513559814489221895843,416153884818533009078530696351825567634163121077454759536552221525671702435492,46606696265406812718246511347282179557791802339905943098365605,416153884818533009078383576779902442303760719762848329854924822569942076626598,416153884818533009078530714310757687156298179964333983954237967057770790524583,47611228870134708796136269055369852127177650027582183884199592,47611302438900136418562537785470594954227306599826098241148585,381802056492854427754441870078394446662932842266555177003547629226,381803061393102430052612515509863756392359897402436187575136032427,2964487382375605909628607960184535084066619236759708882733841365598818050712802988,361875901168897205765210932639713755379219999036931015221917700483566088492717,416155762093539334705810104844580382219658093817103386627647526821857403868846,50799980834829155686635147709984688101824291397961401574318997992251856559,50800263927434000818559372745872960961198745570594808977687990117732718256,416155762093539334705810104844580382154315239386310599689505727449066085029553,44174304341906397114564338304079690076365860017760094629245156450200196786,50358269068633555390594233828538555988877516592106585720132479787220604595,44174304341907602367149365764286488766639711302962365559423961079942223540,213517286874063603412596582970558147081467910854074717647606948378061256791733,2015918587343134185942824409020360505931542510224341630041710806381760331198502582,1689843540922891712004319856237481288197903029544470585934900813109174966607582903,361875901168856067548578008280956069412125576747265970115448710282800487962296,209897900473061527876384194547839488390314726188795978487477736226255180928697,459578127124469907849809372952875115331113694397398054521685667174687572235962,416153774390591460429510130320440656992336823152323116242791205734132449810107,416153884818533009078506176423171713412429387525020354589614321699716764800700,28413407675064510696976211442551862111304586694718819682366873809536140189062204233405,416153884818533009078530711317602333902604351185202199345735179477709961303742,60628067632655101379980201420373542379442548056413746974955197207816705727,50358269068633755963583673727203100325255057570391364908346305999820560064,126052071914063144473697502048987964201034091224063024593798335783585588137184698191400756314851251905,15387215809822161190636899013553041512969562215794498342118004176662461480897707806342713548216002,229280098016810410137092900330355974131434745698410001445818155503385160888511411207542467,11304357639443409356067321682775713128007692616643533772487,102821304008,229281251513518633854179672409786368951770165476949211117936114078327069379751058042099403,102285481676,281815159004974887521045105129060308686,233962301564937288689946673336139388623,180786691213895330036846605238414874321,1481004571746467187767210688394810408146643,4650521555388888317415001520405769276397846115174890420931536825902621522996973197584500371775185515793847280711841715946,281811021304280432974074240026029594443,758622599996739130948054557488632891735959387247603173958727669615,496665130046710588897761671096318135709272751239513407126239599510391557986186,3416663633362333718391190289341928056698631716482342071308559831985073306892081049,1878330696540663281574700232178060893768220302793174243844831810652423842090190812965809264600,1032623221461667811593305633414341694730568911421803892490490354526697929391672521365762497607090000992237,312092293995974827782434848575572899768960301586185806903949048154347361330640630105953370408196071662678855236335060291973912575]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1325602465599730262659144483436222861516888794744808073630559118887718934033990745316568214014968814663273731731548826348560021743913274037047986740335809837514530036062514122334314456574125689933479035895243856444001206807745915950113522362374568383213182074913700516263483826613719913846111112536583570243190331759137039522372667002394263567808271179244664116543173649592567863774615620740631278743498283461724918901368197976179337893343368356972882212373781981244877670399624113888173640842359249738964572648951446012291094038466042738126426976017239106886854275721904315453080403079982295583291667800105076954329497907019866983730135675556578603941316746147727150135263705336944811647921921914601055674065175805018464644270781841045786370528857000809085484549047248751540272488490283356508595758150101396351527901310635423772113083857865435944897503340909773724739268247520299735125923496608768885740809705881367644601088588744551868643602302557349180493788346557402620854432831924730192148979374725434650121910063663381771263251623739543434553080182136880934209281136872912573174480628632245546758673457200042621839189024945180783050597045390708748452807494163760511179370733228964576976886201915704056407965327986259672802329274651375002961341801551372172388392618891444336117227526799835789816745948574936128643686889033447915687951620883972898860557684342019664253092602848964382378684965678525785871842748072187210372516383434160286945582563393866464298922513097584067112894840089779556774020216787756799762332183914670454852117260791489457194674260604833802657326427906585528429408877603393486057464156570686837217000589765590749456889786854164457439100178134367643589889112682002205611958458966618287003033277154780667504334211155389387309774284381469172995146245985969928914199247345020687519394788094036119340744791117366850232123165819037193881350094397576625185004098389794544863804823055730667345953900513165538490257972308006379884658298696131592314363718297156763466111698380611747250985801534995064361367584333836251217179765109746347072770059069398025532764490406546005830400757193219220092455456926816636518788539201500384196875408904988388028921733147885708669865301404101246548373736313507080599427879605604759292139635875750964274747311618560346270762718694506105847337920656710589179569070374157492583565677317564597905528345073412677078301074956353146126516770473674107395199191204724352526069144810638172727402774798872749752084675362053134093746956937311104195505073192520254680546776467854498060166804087403059824910875784894723808857293950428884043474549185192696228117649600039816057014107838535378045087601636696713526938495122895636597584891620693962255463648294860634018892473514482876854469720134424699556592298948819783684350699529395253458365472065223522422247188004725871177223338835424465854910631095830361620392088047542629889214140444433654714261740560284020683435454889244420205598443887775713672770579543283697375812864837035604846281580066118042396269260199494)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [417058068736533473158445188102374608096984429548314977244269726652222720448636,36997412991305459100454209546623121,59744536211110488086222205599387331745485247361098351064719880969300383960,212690516010925636151815924593944467708,289792230989302851790598335305243826436,6214636341383513341562619463019590977155937616177360828442949586524468,30830500683885788332508126117271873,200727545574647881112422679466401405250,2874765256281929142365813836708087888943458,364890367446768142612498218911770253669,3169272794910591327533938547095,15387285077003681864678825277156609750205585276915596512673922306006988799213881289971802698783133,233962301564946962457776897199837288862,15386726914223433325059250624676700817688574639793761041037654811157781941394637836104315842369965,66696020751470984332238641286424865389959195665997090630244782,2236780894606284763757160786570403132777454165503819679357200851108034386609952369157434776028,1032591779732499055796892778694827541518066008717959296297162782300575999034835556094279161486067596630497,271179956122074826550266030353585805794,30830530399284353119635293014464995,417058731263663859226079788234224829341024558290326648060819481558238855862763,11329720546860989221661848876446249963960146414,36997412993723310739679069849524720,29856974723798420806612965607774706,2896789904101862098233505382737173859179002,30505942508893287263437985714706939,12677904641986079789634276628977492568656955739419024890367]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1468735292427954869754281575275084379326507068698375502048293280530935485078103284984123190623891430871443564271976733501573890185272617234810674799972078965276148176480640841425235516170099520443842209673869058019773195196154430794784266742065262241820323324471353867781281266402780591484450207835712379326796896552177976551818090042722963935850235620574202462203913300090454643652871170687503191894266720729224404865087866784073449006067646050825660114753172163412411309870620869912066853214675815664432624022298270728785700868443143766600192330470919109199376719518767400253197320049372276949954147038207330552263480992537538131222557522086803755445687714150044985447990915641685856785892446922196538417238588489347502034531901608832388514055987608814964891296654034729654421239126451352421391322366113465383149888678122407742690310790307416642164324483840044115801144928595804420376279333205388323954466768097056700935423500371933014448866600905360820844709328631767211448031539639839059798284664404095004343185497206309814993182892220677258352251284597305712741902678932779576488455536353716058290368639826893817255388170362980698267352012629757928944347787929429241934639334638012926884081560605177028070178389505605947382785254018137547207300044499952978923637898844370752067941476447434714038025141747596440858708552625806951461866579986878758251465699951622338557273936279761536732150338148023439971487826124787558403036678060369247268583174233018459782944015873037400556419111007327257555250651313809040903164082861879714204025937707671371972072748706235742174983576323815972523080702585573439785702117818027828018491394287429867532160810620938015540604263998486740983644426567608807652928394222298461475760360018477866444597973688699607267074193177618592641247703233821674033649713608382146643671186801664981651379935951292555555490984675729061753438200284169224323817600628778064667957845537538719621392920255170256299767304126609866620106917365669154227282565172663144973777159420237289455524693884123076288878271462887771685139392451360231491447593463526912320631521039346070499052429724842754687394491416392118235334543375708888108283868389125233925038523802627547153293335410230590376243418840462737089348279191610038715418804658076681911184422615024863047580422685871359209348132021286138168436245891466569347187813150230244022292637121588061124570974817378670030213679498305052029473219677948962489793656202638615426367123261180066727203387628751820985889635953112958951983371446009532353176079329000659714935723344358724341831716647034533323997697638145508277478448132099498597735201624097858102955054284532322670515309502414187756717318663632021166620913092851962376497729221913841789963481810837387041650997823773974079913443548454248699260995191337916912798599538108770828097054434753845918934751165678733814573005942644243635117020202312220632293974083126988)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [29856974723800044570458016686971594,94768634581,233962301564954213651421284744609405654,50358269068633555243456692742603749049924272971107940103243804929886001925,29856905399157844138796057965861681,25962752021863252519119547878775603,271180036954583449817358817478283369269,2069001871613459173593639282693170227157814,3496097431895658550305350359869,25962722369331634455210688206871358,10142324025361441522943000325823297,1921986594551649649267268345641602916653892,1547527821621671328104104065539780591699103980951018314,138253991913213185178547718289151761228,3644646608061215570974169537358,38182514099435538018138931720245018952841169473399071942304062035891806220913663239425395684307585042939790859088,38182514099435538018138931719880768535548845272601672834774652240896354938591387079190680857481540489463814265681,38182550829009564991950177170478360179720947378573406564433270244029113520249297768202310042641995110775844346707,4660951427059959950876956900677708909770302883485935825264574369985623735126998855807565490089875573030624084,4660955911744331664056418111578759015686353385261672799338470095095304104909688616397865177201360806720150357,38182550829009564991950177170478360179720947243770379608291106937750530391097629644617393359628000648492738517846,38182514097195793275961127509687658189903548265879004639042858617278945822019075979202318517065849120511450258263,38182514099435538018138931720184310549959115439932838757715827070059231007193283879386276546503244284027128093528,38182514099435538018138931720245056006309725414581606078948476089405828168091925445888611103806848015197544749913,4660951428153752199479850063506451233308809001114332362510085744856886814523755757148894535177807432679267163,446097317110909466358946653,459578127124450160188085394504205935406696899533581590924089975845316921138014,542082212434618677219582208932167380850992327551550160494368080769520871631080303774400094762897260157791,209897900311315012713530580127474809338551684824132817308269586583129657973602,2308629783948037376709519607059730924837734,120974352219143707451026935364485290856,568963797248530267441034777913852995801520934245325305983971305920154632728926853975225750899309162896234,18824324472458768444223765541559151,281815158995071367797147947480680504176,34059133503148080270930208334739216335185496003659712071403307258417481915550208891764,303082807224773112025065313769204489077,16414829489969284058152785928357830932761713527,3733735970368301969457898134393,29856964834787577560138378168933248,16714488300617575247801397398772610,2198832996892690588942999853957,16714508107658203813890193831271303,18824324433768419273541641257098120,1592493111791246718217807606871770631120832562083699593,2308629783948037367038113050142697527188362,281815159173334733749390673818695244684,1121690325927729067881285032815872747019150,16714488301824730090027308998466448,244591987909763624186083913830461119377,42188184505795003966374198772865938,45191149905757299415808976963672979,503902135624042852718770996602762941157557002569040400350550917661916828801941,27098557114181036642074975015213975,60517922814979700239477491194219491392155879045430225528969811420218039192,33332055526279108402201168856065357742220782813149151198324611721509568427061520112538,168165516615469024645467097897320979356,6147249642167132996697464354862654242360739116494361221231203457440669,273044542798618745575825291329394913669122822937467097172875265327361912200802099136830366,204715715834702797636837746145348459423,3179183572912907672899575454628,9188887149999875255737752459292116464989412267,16415090826825700055770409428463068463292259246,150107824853938958029852747291924477601340116538284353183190605791185331812467907282688186909234830255,47371563053654512606128,3179279078495198955583523265459,1481004574261951502112378699079318522698676,281815158975263118242762285837320461237,30506011848043778176200983613021110,114098478008,25802790708473971393221650700578747137695740526502054955656798346169761334644436114363,25802790708473971393233174856861272105978661212010957532278646046393399941932757818302,50358269068633756306871654347221965664389621093780372945364731888351321024,673056362966996559448287716521536933841388641039965116920099150786,33103031854804450847416890883316677,18324621684712247166571013842913581955107381468928497026757539914713023254515425725538191933709254,273044542820871633873595674763707270917480320735093247999684185175604139511750438363077580,1747827161026359502094195381435814470261713,18418567331989838239479334831397844,1747827161107776361942944183428593639529429,15253227724478072999234169743442181809570643446148638235313581979583825130444175618716685422566361,941986672533550431836393777442716497484764,1719483600013129849365264392453496135825279997928393125618909036573736263788796899,273044542820871633873595678055921589093086647751688084683641067092967523024247259686771689,19262634879965444619703812690602841338937336854581121705645446026336403336093776796654237757822258292856606676745538316705394807162379253,46935002880625636496682484025362485442386884490554840984707858210173131768,203419289701262185832700105074370647485730291028307666112746030504392859300728647609228284,2308629782487594929596852078492262933470205,2815061002344272952166188209474803683236863]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 12333051141940529412651585164308241171586534363850558067584170450231273822252585434386159366984625168144141821610794021125843046462694183024412644327017230135613057596809401819938689689578197662656854389075506037289596426311020127072925381622428445864139130703814892051828171826850791041628376845185219885361391878868433261663821338030678826547230794151065537656095147679345043879452584422683119651612968936440994174721788229181423132458589988538452654248037747743453315339313876505811103175841953795756805746898650235079498681475440473173344204879753106400534385700808138108702455855618278787511615289487259838525326224535113775246278750849464024416065629992672748744783182026520535649890828511499216761777466552142734019680113874471259564182101996065932826483627700677436452694277454083638060387878694388111415430601025278367810834973801702250320125829639823363480336509520448537849016183533236269533392839775943222024602657429377677854351567499053549744370533579672848139754960624423419801838700817889774374866759851296470693157513950202878527147581552629795116695467068309989306035076527431393059876806139179507895620784710157912272072143473829605385087432692910487796898201550331100043459210114645465765508336812294577501747828692349623099245981459403900421925345450304584214399682848192079352941358793554257577928250285577392524294063426140362759502076357329008664797431290454748540138187654148850901854504628540427410394836804940320700454017523243103730259495160674643361692147410402992160029312108810977450739300074746455101514611107172709314731883405704162556487719595316705201246292659510006964294914751557022113008986035276309402884686272537784573274093395590827337620539407076564450670599013044971240329010433986761031053919011985006644962943431908972637722502765632711648904319556080321499337649648184426467542550814615077296278239177163516683040313958892469957891246653885671911210341381404475919233059805094578039858456548779922801076716964151196254788355328283147024893849307205363152914233008008562568245573178828771328099695851892318492663864588079744634254998233878497195386757774041740954464000654133004560501450606785211638226379409070829825178145293609507702518521623112421312928182486495924420691437420754364949156830396571817659122110167046902744278335377000817026451720390128672174788282131433329311551567988595734525185355932751380959056929931061084532449907708551750957482711641070841844711459729292155997829621058771171697623241968667133469690972871571149346045355802982023545715763907434071818707511627419456077995517907901592633406491249689272332218858152908998500302204641241928075383558560439072523128188419841816891585390396001289543388848407707349827890511064410760050865894915977006496610852938440059653431589676096063661343484241911318385685673923094684401534221917921232863530350526096816172520892763984837642296306428376952422503255565053489497861741709077206607852959646287858527684820858508879905813107655488583683609485452587536690302158961142101495562672978241317175888766459984109977182810043517258061164843995299345045935409411762749280892077131222210584030206382728648516812652346027381927725797469610070757)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [245263174269982397153456799217038072832,1121690321708839294546103898180257215159299,14767376979867085314798589668498437,384490660066660377151706118045704626444131631827332555005100999583872454499336,38182550829009564991950180651741015048227442331446115229966198914327094873314820929347954404816860176282636360714,3127692823488630834009618857801012214456284643898751555428848308362256,348932653486757012514218377358037031954,33103031852386599208192030580415529,25962682755250377268998695906450474,217632771237051438644796459,281815158995067740428888890052562918444,11240523041157468283663299280961934379961031730,15253227724479105056923549665807247329916602617680660078244236901330884827423507443760018423553076,13045727517036719139707844584805412741384391044381335657529,25962752094407951443180841907821626,11240697266397677963499835107559735097828088898,16415090826825213277970147000060749493430131781,10348547683050981102456519965861136751056395336,117294695244824059023558765582905348122254715755602,66172145072585287685800375593769578236107777816268659139508507432678445650292110314029464454411066451,2308629782325335652764685668598307634027605,303082807254493345260005144928639523926,28640545140307069604022170619485273,136925088099204199456487437825173625947,353584464723875827563219733036420635741,281815159173340778526134768148231232629,503902135624034625195984390572552166311644215816515486671222749762600085757047,8118418713364560287315430359655583623898766463,1922030465241947428270996558686263389494404,9024147946090807727622075473780297745745379743803032247482,5689240100914433860169390889601682579294168911208635735235,212690515951475500046591039888205815000,1851276983873034336879468875157635290242265,2703769857682865580741826780379,426754503997075399563648220,35340338617475521978669271410680730997033886892227813695534963671548665072,26045109764504645928578820706049268,6147249642167182036554772063306121709465607926388237020883113332710646,3179184781248341435960600042755,3149754725155406223257270496452902347891176262820543515471204144475219128510323975,1023778252741565632822899702773044171239086309555412345,38182514090475191917551434872071343251933010084218163170439777827835185750959020056520799376077421029399092895114,56100845596246357444813679103971492916107685156969788026861596980368645515,38182514090475191917506606155298472181503243128389772809704607976498881125152229604139904530022727065353672826252,233962301555043439782094427577488285069,148883353333372607159640141145767419282,1532004240689142429413937126035525145068460379087680011305844209877387204912040839881832078743,4660951428153752199479850063417522908774550163029029846023413431625575466300543803966591110659730149115796914,362235156759580766863855809095406329267,125339541607165002478676792295982652324941698914258960931663413705265183818079589915729332,2562385145275783349771046107195579782363415528373666561969236941434607935218461018499871982687771962152545518163675159991,14766792634691842099171140026539455,2703807340139288344171867839937,426767639664309891006307780,2836756655686355877180849260264288770170312,17363525400676741226647250998435273,50824908751326396104019307484802440912455118907773100795403728,8444769047481204243402687469154312659369773065571155884910085295696317895129587333928788857232865,384491543598083569680454662209861105485777645891814874531776255333548894199269,14151949042643505326944434208602883235205718990277243331045777837855855795978980382928963891666411,2562387610757328686799552798972182950876953587479851773021761436349822066520310333449327045712943670391931417754064756223]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 409824362545746365834975511216703036116517227684772113558376980803045215443091155204012491065967948117083170470018929803465618360440628829774037871600023434155768573734786188046344116791218670850643460739336543408003798543568739072426893602893341920865130838716549405854439993397624512870293259053214577240205149499647279136864595630724257482789778264706077321130849922022917773641782555803467031128990074697979103856822527772343208514566706356689200759355608051293164449063616245147112073678104012109854280637476034398100810276882587375787657458870644359045492014698274099813167052902492938892576245982712076314853087088782376141785083582442472220106524552807731635587080624116950968526692592309635531318200305934166744961421486299950722918685818054166155434303959951662701782267280872804942165053448660587320807674488739242490179246705783933486875085536375593605002674822053486561992894858625064994367198970359142547189501963004333848796138459872837391310073795675335518175724887965188334641360527711951845201121289750989625174388495064791026636204968146101383702796498188889332799731432940674539615859816516065233016436176572496803796168599132562951495863641560909887371977646190520726173606105238207766836508515053612327420248108227126065740733680102595280386505727560289330488909021698023147341866907450860846764727534005830687619984261465162397902140382969364655325861516979619116938875999726523187139914807965276959065249667361957088533942858551552788701545978482428669958336183147768418008036422238393404983060766821425961289234426142742701979664329429807710888581238730402490294856284632996988513564138167098937827108924410218763202741705883457373023207994685482665566260305302932159227194850359337229185512166639570553840042694462063263380617241056204741475550670718221355989995177206388245959296994209270531349727944611890431175994682506002922942823995855136377724432422517218736111614687005614582302566867515823829038600345201218650374326257375658950779351686110712336307251788281548712219673650190768714600639200333262174321993234479584479340973080820673690171451532469493425765363817282103722748272051318574311989932758760327019108604347849097930466761167432197698306865661572737298281738168306950503730377531177033126253609908881219790169044287300556027657616195306296634801629127727256209063702355173594575993688902830717211934616339161442116403274996036742022707760775593704675821771571471800204488651242715459504808342234513911829009190736209375610207298936942892878441028305147184684021413624935657072946719930245156409987175355503077139491120496130439762429775928616210634020623394377257673230884985667964281048693746843062133305261653782043035025461381282376460752127388768103926318351672210461753325842845286088150364342265319199139090671577369480908720851568204711450647756936670565002936442617709327916578750291396717295831460146478467781425118889880710102956075506323072934590283461296618058865975478399376539547482176045182462253921357660929604325819377897101784967240744825180011563553582084411114401269939830450703042713)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [233962301564946960096413498573700243035,28559851264043388645290593989172828,183440278832886201201612417223698751104,3268295909090913988742438035284,34400759436557670040780546606636886,3169277632975053034082530238295,3169281252668854067275066941273,30830530399284352705286530546442074,2069001871613459173593639282677774916886363,3723869935167637605399876247388,6147249642167182018585609253829584492922595464966311079260455483744093,205374771892911834780671069937054592735574455017961731012211077874872867004254,213357807742475525157982834647926579039,14318200103127936892524263376819500503204470624,25622302284096070887882146874579395477560073167457697453745865208072773473,136925088099223546697522448507526455138,1372134160297542515095617588001449681362787,33330632668563431869335410119680396745194593439015159750933877604765392808598255705956,8077654427805821250708053661348790911875530793802706540801208004922070225401394209861297717387110,1547544265968238615454733195350015801673767667168812903,134472423808343525672186717381100619281996276277099,1101580559825538052688241634982946502166177450197294956,1592405421380752873125748561815830251067470930804252525,10029321349442989825913176063711115724991987802311755210606,2060145019191591904061881327471,227290805048913851368936445466312323371125534937962894839167201651830216476755205924593520,4068680745674247042841691910652872238861022129037954106594034978811471852085714801,227290805048929230226927245643842925556160252365643279980211488048019823819536182923239282,2896565264570584359434665211514711220232051,14604483842678171126063670352781174,1719486315767658156112262115508442358674566173779553041506296345974453626998103940,4660951427059959950867505634191708029968657608446017188684644528381211068865833708914508130428567099359207304,25962742186043669632255315518955402,350926333013140101358080030046031257483,167497494330895010509609956180260986765,271844407573464186166708255270979116943,30506011840787713996916020431527824,148890817963349795926055152640149036945,154207648707907483289269317788803276697,696978715322273208258412663338382350360474,136925250427841938644420574668698066844,271180037271498519054347108591663325085,25962742186043669560208717403037598,26936109643867417779956117622103968,9244387291868771021079053049680771074181531496213968920489,273063301754418373542906459777247787380650465543431135552220259785874201707669125221064618,384490660066660377151902289450845474935105057547536406697363455071737241935789,13045727514478734424337981042334009654762817746528887709616,8141604095638547892118309990171948469500227379693858660273,996767506261729140419416827554299739851031915157594038,154929522191866393619791038248161709115169672798136,993845963730354090201972629828691740098415605212880825,36541956938209240966662420811063165305217582473146,1069699889406013868998261841853,117295497826635274926587601555193986940717346332611,9991414494102374362094068463009369012697046988,1263269723478252736305736093455941511684045,233962301564951795799709973700011892686,28559851264043388645290593990746065,128626952999588363535025632936630347485101756391379,370205900027974678770231356408006352857,8386791446458905734865920932373270029564791327996053135322,134831242798593198850035110392935510854925107666914,579284300198148244279009890291325492694439033891186931847733026788,194385427414643349484000051543862620792336174063589,22392612142872231752388036582809574,36997412993723163165631924589043687,13470597561010530488873311947834852222663073769,233962301564954213651421284744607834090,106066542606493086379902592935316510124457564058732461224697835,1727521900522766998235821577996274064149043742667779742761030505271672510917595548505755885552,200727544861498903604052904536343158770,233962301564917944548541147568424263667,233962301564917945138945061925138472948,233962301564917944991317063940373487605,1782779950911001474832217448439,1782779950910965402052049018873,4098316279868747876974526098488185127980648922702576726022002300060177015015481339,10348765459113187840815953713333147592050352124,8077666650021679257624570498703804584171073513341254173755322521197325636711300810785378666815486,289791500574967903547657475590698180607]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 16486358561238748166371970686749402014951556106570461573558239972053100911350136136354404722589812693871089852777211521887538715535394279094367884483812567021158991036632401514643389133458269737370257470665776259927825541146389782983516103263181677106044417851490197025230568326884337485440492907351174217987254445639220727808475394473479220206765255104991955738271566132998053700805747313218008308264178844566506454765870153161930826126810726997325755738314599907988870907578186968701252785529976202420858236224201674702386320266481943247711685709683176738177752575379010536398853604834067948988116446834870798094581745854619158696832336842333412804180684371459166819315344564374859567233435779446694390083794280302712999303493186164455783326763340846940519873505189886406908004166818318933250844553865405482645745572168959429820495089023956743514182514581844090412259473746839218907630676771221648145250723441470246011390735866955843679748547779962249448526389703151258999240303691289481380041991283254252555010612676742729337574083251827220272499388059704780977246865527149980713627769085026307208406941437090978821888170023172017142637856795580722368261238785713642380172169539767135147450701923646915528152987415485070984377075753277035569963761363191005879029204281472714491476816429109450136413694935021697290603703149764935909990738324997294523186216959957710725343291020993946226024397947370327783655682706619473058608210466454581242240989007871728707786623515388198664368864264845551787701846184635002842704686400578461018502661491275991489380449549548258155989520909406780636444476603811785305047007021082528711048561663300727813173250138048113529268030486227114804969947746427115237590841512257195315304312997122001488457259699197631468924356308372283840390443636161497556456888360648055444288154635956881534156888291594746351064978391002027968225690249772772544629198234409709758788067949937779740800595375069581262787893113566908101716338199430250602596799345388056230348652383631456646832227426836076500267654808562179595120817441070832672706312066721445908735785994699328994861483860419103648652118884410126068908921387426615695902096837218644215264765888130941331230803004964040329439876517310327443640732960505293262651927014070710933849579053394046720367621644389629457877528781223513790460717036994706225045339970748290177175759954207395963981963760785437449479956503365003886716500661452366493432265088084915094629940926857043126079828627760248700706323635582292777192704801796152576861208149521571188649700592149493275626411162116734718418574721879555154385298745286908076921420854479066876362280130267382775310241853582299237814415722239240722818726003459196306145677016004126984574756412501932034170638220750367273641732318262076717301331786149568757721946483849359072068951234117347484896400091248203100224688128300428885552601855493659742623302980815963072225865404035330306119078675512416302343026321620131309801326425377327163129450773217659426613186779778760805454851239812803834742879699509755558903096733568522946213841704286652214987521627355457640607155286028217374363451809870871213571654233890749374723627490107694052672173614)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [289791501119667565757524818067067641856,148888465094892210810188331483708137473,16415090826825213277970149656391896107605073924,30830500677841159234443774994194438,28559851265248772635991076624146440,4040897443360881755720910544906,30506011840787714267134203002626059,4039037970498061957902032341297582065588869678993759704287249508093962038329745424,233962301495612646489965377941788434449,233962301535236401514927777199328075794,23853213104339695100575195242536979,50358269068633755963577687416496592952883621258348680441164927071386083437,30506011840789780032247877854732413,69453588531314729911894767087826785305596325790192041005468671313018731419086080171552601342199570558,546329209269126762632302446688593689638892361587204096438724305026,212686783750385253642010752775200612485,11539956792213669062206739265338878352549352035483785693688065826224336884312897217322224172700943594098777971818243660210942691290226823,30830500683885788242436133570355336,2177945404801116462586411520497713007829130,28559851256786291736534893338337422,233962301555014424677034017337763700879,204715715923878002532706965746575614098,27423036036831769076487460338376852,200728275761249002707384825279825780886,233962301564917944548541147577282633879,25962752060549764190503218990456985,28559851264043978941098753941577883,137395427066677095457646972267588914289944867283102,447606166437974528901801482594923707482724822594568421091072647330,1793599585922177082158015796875118226348868401145768611722850992210723424032956579,25962742157029449979516414812233893,29856964820279729855037263354241190,25963197756447100751516811624718509,25962603507745049944881226211434695,32453915510861569230414072198471881,28559851265248772509883690526351563,30994037522091017821628415673835724,206045106079863439670147307086117806285,244591987919674398055284683396248674511,8367202633982682242783750396472880110175501935193545061319981685404250850512934941533680084038658911733457108,265862394982954168886102676221156925653,121319354978374359577964099074269142554329829449943,233962301555033768375591555938642796760,8386791446459307148279494483589817672493698998503160783065,29856964820278106541585164924264666,58862568374311256329405420677104155423026272332320249501718621103188975837,180786691055414826935007816193742938335,414717571815376526153739931201120297252981032731683028947256484082,22068687892321207279888501615796468,117291171465731877145556743257469311253214412218621,112906711155229565046484294556570112137234322366722,30505982130228099583510535177150724,26936258217225494326579274665304472,344688012814893297141891077503313721322220530138919095803704606131889457865126,15239528606992593597989785043111548925534610747039181158190455622189200062156772581853,7504878509975251728121219007746262657324887845018754682460412531000096070775566178271034378137633564985401837,3179183572912727533298298298863,78930634136706713881492841801656200416455213883890,115392591130191488309097937330597556300598689746465075794282635985101004843896613123039742,34014232594604305408392653237662459578951179574406638266027358280139219455]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1710469414198552477010837144655339309600321037884869828967609754220093258704710756845061970376268538315938150968222956969019771571542076760435026330960142854859947094865066904860648027348255603981638859539436437470304628736125338077136287479808096104479172177883855842364830665278266714554962092717215005727728496067473912435515722065838150517704882399226673183393372991830028685372663117981350158880233451352787252011163455205337750251963818187973131389389772898317132440351764263712013483541545933351361040295283188153308304819019130680946656790962217957267543068889504037739424976727340527917905276722721081343819812074027482113691272763270159331451275941704328153410622436090201837433825959995488252390815479577795912426425814709379732745641046496181868599662541586986435985833566076000669584617911605062445301969323529472429422151442242101731542532167769540439679180590461622309156924676387183807362971327157180554133470881929253940564565814199814915394897741087600570032706284295953652330316248002189013788246361094413216806218245735368360282277700317764961636568651311251657757416950351987152469216370633658562671990792179201646153903563553973278725417231362453969927487991062801509697883070365430906609161792513988341063345983928461841088299739313299743949375630375213709584376693160828950735151913814384793053073523267471529504328201514025268201752417334727321409911800048639508133940992829164508099215943919846677223254309937589045808933502516778375839996498189071658328104031090850747196475218252857298420291871204995638604424871991901621296036167551299157523775638109315753539754502462004382025816667999830390450559865854896344793042634816034064306184140648450986992328930834495596010681437853301893321153578849599108501094617425291107692460769850425003394072722642865925047017356552607539337456035283057396740624257725316418612134643269088636364069411490035401822208360791153062236215777251438779385809085410659139346303417957617231740500819333315033858515346759886703687686042633907723410280966646277254762018082491182644740162950976105806962792560879820351188302341594379437118052004019491878198409613964687727668006921272551150015251267443116347737995157883911972222941056409289480960952108887157452115317787455901698035125414659276646417221424814251693709505572185540756364276035070092850219402379356812278577797372440756468235458120944217328908657149987271363984930764201194730671796619991556284772509373970927753880849267058669503113805013324176877795283869453472014185844181232832496390128066347448583851991580357546970742695133565976726493013094797006399413256090315578772027465024901964036836474725235264133182872437955081586064923274983976820646062745673512700656110956302464379849813888741795136931029620754433709402588651818894202515981799406773932956644342603226914361762182259608141323444729440805700035124386485804708497532021234731819794580899617206505386769306678374451075611469999049234552299957462229414321526234628806169546833579259811113365704516357898126186637291587124819110940590285507127938788)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [251787308693399508686817379562502014551384293899197616393203884646,9244551933682148928286625305112833610471177941378172265183,1719486315767658144588105832983474076155315856522010576267900707218392478949581587,112906577339868008649890720396664200261695747728368,562239368134639263873786973256418809439053562906753402777811884927825359853003696131480246191118828545014,296225573467429316657818662687406235361831836863862281135809176573,213350505431241029109563999731094496255]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 45001801489065904886415146974041426415444539489306175957628421173625294972283882315641732112644463928846555029519467416213718451512633866337521056226645355061363086876707068123280691991436734953111737005543376429139616528657908005817749320779944792966612506245488738538767699818093629835274427332363361562161828209058716172343211515066413108796678635240483812840559801164004066715860664996855943612272553898530880256318626780226133056706325301436490450092804450146843653172547875134387087171122269152024751801296278671463652835162386567009905104234965809165505700939687922314694384420201580033411657262893844350647296963154252574472113907502868337472983148935773920799999747529068056898566207880365449151804542850114687092481325261835925970473353483853407622584686233885456479588925678868671572145361257472825347819562239383195391113031598413636871956950923885802337892670861015841479628032727367907163634273102155770291639331431923348491154343028512482575620716972615801809372246137144558572184503862892938350101320254585829451934438948016690280250017556175629262743363353034851314233920188098987418440043405591996881891039088914661432219304820179375834091867759207359725644608902115780255338421582678156380473813717883502586813170164725880043541865014531588533463166474738094055767533592874042283075522853084285897890122131683604818201554603137428810609486203417540256667469807246520656652611629239657228812089491900198641825531621290599534266380031655793077129469560200098728540885502476468596294788292316494199465815519064298099380092247650658957930125716795851619019040400994352398206925436382644634951159652223042565221750442762955646777073109630620134525746472715160768679809741960076658714961858265447348912436062495789586164806965803689967633840107818824696279632585473966245480596974003317389984275521932298276289052632241702196677764744973278411571696328303342511626260739627374753231619401688990135260224189509664027163881419663864803146253251589429317150494416395244887650899270093078909020051541114896681261097242141937171725268973308955776279660591806289897566038381023283764139973352318181602271882302602946921099552656725753782352573534318367865315611248493722371886601197590449652879057136282141114462586963960876505081512985317732305281870497098767685891574765798642616851849577799650028984959011646804480301468112260822287214305578881949813368637935407547830773453544409532980261838011331946637142378294183473251145556142217033100715448750764133338541729860646773408161130770721294121289074713279871516450613608773086129929070161354562335337723249695475713583038162355819240781342717002917347004117556233416262989899781573184768553621481053056007058127101299849210145230483497086887095063736290354807431363361851712054578383342414873425039413525478248747591507571880514030248)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1022707452893226698277043348309996525929916175130990091525402901183779522164013607933572129857,1328608593064991692509823165238138918020170,29856974723799896870402433857528910,28559851256788653135966705682490454,2177973983284185192088931761632634967270488,2177973983284185192088931905767614252426329,5516518345920857878089835914333,204715715884220399208252957143729349727,289791501119667565757524826864502842469,12283359695003922373087546697964693971963392960422878048601974188080539884730073310422714370073711,3644641772357612848886253528181,993848156205877428237341806108847068824440280237319290,29856974740725743986936139547649147,21419521989665897448954030291264694,3424326294978715142046104531579155903414546703996335194549060033324229,26470723950594967311720583561916146122560259272006751863361916486098580137575491839176,84176243617995354821207265895082460689991918318382126702012870516270060707940817527590768999400401421250233377994,348932166708926524136348511668171515084,212690516020800142246590349681066222799,1592496034794521379358462049445656991683024179178841301,30506011840789042432707510090343638,50624703590744204852751456445449245129824938969631363620414679,38182550829009564991950177170417651776838893210304146423702871971917955177377250284578274221823659889580075754712,21696115886713367581569410883856090192613504910596813965337821,1604408734238964923575778960157139717014373053010912483,12316335193099693461217615327968228641120262216510793450755354891531720539682531384561105543210216,271180037271496099874416167852996044009,2308629783948027461099356543830505127421162,1104537542210353857928270353755960419593585397139547372,4660951427059959950873475212893556179037789529889100212017880390317371056444063512174393052810899099092100333,3383863337914186685469513839287511856852532289625148638732416443491566,23773182456033116066365503449166288686353065201,183527696029837332088017692088607380406860444195729407801936442275784446312719699094381813,30506011840787714159045607016867064,2221504870350317173363283424782690040947961,9833161920212156052043307644235876149488789194672254133498,9833161920212156052043308536711416311733703059347275687163,568963797248530267439881058861292484127033399468507957603106021530909554304911341420228043265205944296700,24285243696110927489661419364387995656300152643975862011440772220113154040708370801917,16514568127208011205925978273726288930312035835984700672823910198408576116483879609598,2964507287122915953327809981004394001013153220405147583652216973631944017314325759,2964507287122915953327609162800694844728820024082357611365234763467790681998107904,2015938492090821680410886019741978629188480937009851126640014032542545291640055041,16514568127208011205925978273726288930312035835984700591743797850805652115272439440642,2964507287122915953326403910215667384522021333808506326162963833288986052256081155,3127722446789071153305926132134467570223795388875720427045496703689988,3644649025912854795834472441093,29857420399139886651762124353086727,3169272790188116745079097402632,135287342098088027798945614018365758917116197568386667911773472348990571018997549158901001,198944716358540717995306352370383822102472463530857843044009828211683638087806311616488714,198944716358540717995306352370383822081516356928579358825616742316573034939714808865891595,135287342098088027798945614018365758917116197568386667911773472348990571018997549695902988,198944716358540717994874988286392050179696178396512912414644542111821246283952570199713037,2964507287122915953327809981004394001013191332030242728760124871587976375354008846,198944716358540717995292913535066012430446503270284229449964039443299768191251807155528975,198944716358540717995306403381426931677577531499958130367500829783540303694829742014866704,24285243696110927489659779484260987845513489168729886002259410910665353616976494732561,2964507287122915953327609113748861627228748586768700083434809596213753526249596179,16514568127208011205925978273726288930312035835984702052027763246722164929503267398932,24285243696110927489649901435186620466698135790791396051518629379760848245785438463253,2015938492090821680410886019741978629188480937009851443582888268468228490371802390,27745459600697491339098601662843987860450340244022761273030788700587136536830962574615,33184131783868959159153752777827608,25962742157029449907472015451137305,24285243696110927489661426193972790412580538343731206911268836181397595048989025641754,30830500683885788242436133569864987,204715716399246984997026656185748170012,198944716358540717995292913535066012430443945062599525208060981314913839607110010118087965,29856964820279729855037263085741342,30994037522090575153813840025560351,1108273906467537123728962470038452297049015890480223583533248285482930757787627922709371004192,25962742176372263093370275501614369,135287342098088027798945614018365758917116197568386679210617154058042905836527956020110626,1731606915225889866130972340917826519428345014997368618703085070666599009268061666331517789475,24285243696110927489649901435186620464140017309067948270953067136705354697434424943908,28559851264042208053661078337365285,183031465566928692324386593296303795445898541083086133388068904031659001151076642931615015,27745459600699368924150898391212775584775366735773701418702262794017830428674320770344,218945261953390757099367162704482205326739144209114245733318023989913707783465,993848158881901505218739533760214541955515054213408042,13350953913623884282409370062974639843890191974366526806191575368361593125676033645155046717400363,334955235183443547674368080614246600856392575839583007113069489753684253836238444976091122528473288718901403394876718,1021387040281089140964813280819443372824157951073259148125793420418197057204719960867242465980374454805807,64639672034521352215004396847987929217006876114512450830780053005527586265149296347852072316554422182285607839024,5516497791230301218431796684081,1263271719916741504847717972698755879937330,40888090232353948690718759840606274518602609355417845539113382736180853463208546789154337366976980905033916851507,312791155429172772188447855282263386995219556026021766367736600884453092345843182699493923505200675102080938092373302,159656180682167573264559344177559980082038548957456717364794171384912790456118095458182457,1719483600675697482199702265995685956433196522984116134225516714442478853570176320,26044050114430632806007061286921542,4327440067851691769351567722194248228504536883925422922483831608026450,370016648871583904291737595724377755948352450376939973591229007361558833440086,3031200813664640562128678061106908611761908881669190915544702726957791425263478105,362779643294251643684800548100717220404865985291970347663455622724426088752475,38182514090475191917535141569475073456462891353494654095719408800485835002165518545033830277973140530287318934877,24831619322049413790857518025682110348793329567459276251792844460352220870922335692127,362780526866086780627441466152202033179071310240873090083947826250422376736097,14185323849530489783344925417176293850167802137802480765182617748682092644748591427617224810571139,10220548860367586262202644305208470897259118690473388923518347124056152333187765952387788465099309839261640076,15253590331804896873862139006254686744196866619542088539281664748712738617101303715139159023166867,87771913553174617470562879810520233657088535891569491752759130397049233421921036243990170312985027991,384491543598083567269361025841331015901559432365680695841346123251906088543653,395289557171672594790091684661654041029247653460212847271057763242980008804556591590061887872947300744297083090085293,4287333563724891010890749654580286835548008001783842903830128625266463213799705267772163201459014195853110062689219093983,119468937983320568082317700939691392225268721966237149210971901585577145899381519020395109048188229999636219314033398011643653239476280468978,59054504959534607928976980823966741711344205727514283639489659429136739161787669876075108630474821902901584304301766597417040258135297915647450637024639755869070847]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 64007295953153044259855758060031714757340941489637542781295189093585944814982437826628587884720002091500455638299184795326981249382692426043755255914105368198076663232881543563785332411674852336162737728687564753446335999076685158434295971699667034432851779695522061823017110893015571513965199236889534157725646813115137094273804736001189260159337699967695870735759909179418602276936695180648653990946430670526087459730713086071650533965764311377104870083306169344679099506359531598256268291119730729096609999056625815477104482782218686435940494140747825325716241273856392282323125423945514908546413882505170044152780772402502609494077034358787573031140736573220234385424235959961636598268167837046733860645671165642756685019369363528850945799813920919018733629227418192507573882621405009952515202399094202215384802534988637449874569449739256466160509419089530977876102515731485687306674863095679689309152837423260413126936693625554330196486631096606755853442616800830817124745395552018049929262933511750981019888153030397887888182004475236017113911346373752862328618215061363516825230347882932165853035557127270774097001424541642701845044147742798691522625416105490218454991247649811397100098754866789756687196630189028468112540938548434733164797003975753179893794645947495502630972133962956961423090847534699412818138621304525045543692720880776348413928884283958515915828358650763493871610440677204556814955528064202446682229066609483958324586569928868706689746734546573667325504482005890928547160008998120716046938340697820086428537539540146949986721480963308734236461271614345906812551367551213874583964606429786283668487052157214511518242554337380455598552705576833970666303799246051638851634935898277637557427322845082202249094653625127417278904087252743280782301541183135493002437499579323065173410854529662768681088697404170162811874442443937455287065579319423150398715812363258613716595441761007090323136655318999171125750052763033350432941586712179733883806023700905080755598661938014966641770242890652439044176396212620200353571755901363875119710725423293761761909464569339400968528416786671128248422057898330703193712989848869387025807452952666162252748550390179443925681402623289086066148971910429073532473267054374753189369809248155968019983141159043275802187299221120885757323390609353468518202625315920514532258881790894448620326412705251042890267076527812930402436989773914148509028211640462073821328961484417556547659834704899891521805732599943254673877136769940070845396135804417635920283477386300565263594735234636359840588440976893595930210035751829503845895686091783044946962710312494193721854903864127119849021314036038172773716949540618694827905235872692862573174965050991648284035978314931578765788789479409669861558700285890933149587022191946355877116420417038362778706695997433228367579080926077142137737406220980493658718075918869408189799337883197305178385654720485737122007588939499623814880226312879742700701804120609111799719435632470571449012459405645784095253165921532255772857063258558387313983063088527845430383158297012865727775333665622746098703591232255614919502647130586443846798026706118790160310433382525927486237151619428650038747098988427669667700214800121475166403937345067595350176967318468395118875541183730853398847180067394842580053297561)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1307903432148316760183270147502571356832059793059485439558045917225634108518992733383331784589,87771913553174617470562887047525703139687437915279353456380115110075715421413874249634144036709312400,29856964820279730287382827313309590,87771913553174617470562874379673906501935590507694154365274681394394834903233901235658005926901819293,26044446286677931822882786755913635,1780225902381893952855534805700566524738202742260298029286291638802296467825074963230005794134771723636334394146898483193997221275565,1547539513634769975327450011969782728191293735460513711,48253119776417374165425545797823010311793650325800716081934316002964437088918886326024858022865858559747150686191,960895683739830122454396082631496646032067638015371263]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2244177203799556252718712680571523705431428600921691734379123471273755893280296000810276262662087298091481652419322292386340063622361100030592687696075256192331256630483774689245168268418213582149030298490541470210239588798620769542188010971919615220269982215162364930204106475605163323792675365994443053831800826051349571522769897015327482204869074343120152068463565930485093765550850019166021107192874262147869402280808501088601874875394405831231296767252329328581073484957922246378929179257474298202745687572526412068499884211244374069120778163146728983430077526580130988912281644424503020496110979661853692523243081784306032466470213700536172306461996032533070692309312914530888081279739069865319081257598154114646064986439470479014063348976416233826355853101703013568297364886289304000501404206532525038312325130812374349354850081987900429419236487392577043178211925573768529054745540306517539472734773212694938540413304492856282764322454303287890802422315621913690985175831924144048291815809754866637016028229661816618033551347840785050280325828472353692523024212101412947431462050962737691066924824236741460633960756382177817591809839277944271987337343842959125055130716656207742419843106395631167237339595529671667252485727901760152418513340506660169045635612033894462821506292520494480493666589514135500790485765356076125376752239572214543764350335053874684753220130920508363501127615393905696378651348311386816584433284004585627803240932407953677007442329582252301124777864732474160477710719481416319654438679624958773376143289643649885027054419106882711972447567754266898191765823737632564337403736647438006416345966213597034187410281630409850111682532904504523559577668454449221177414699681289564531093996872589187168699457648387239451758911600695835572829624306690100845686972708908008086286155092780848391511475816518718951319847579375829137375856350752050168419106072866325680712439528170418901273925774282829909300518735211081090746062270585713679912224139100673235662146950399893752553366061802998504691801891746526088479472679011117248173383916725312259312182273069476435867540511824482324837451030816423809131963100321799094530073852217102544277699616212633340890111625532150398480963996030409510831372199024219345026176048525654367421910280097119705348552030432067408932208426175163234079783120921337693057944092471396234289455592663499636034221419883730219705232238841995430294330250533758020954220196430663569658145037544590112485407217355781128738345894633851930865152801639938620692346677067855327720333995376105471821631352110617449085095534316135519523268364431955592584987915602094211354552155040815583892152213205795532641503173150688352162309822628007824197057760489127337209984707194951816917341967363894292)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8478221256263822872448201884564186187509096676016858691099530824768900731798054424159798392530980,87771913553174617470562874379673906510163515568261653791415189573695543978311381385400901341590693958,33575756188971533559737433093086787128231304510930583574638567245053971884955820894301,87771913553174617470562874380446956035706934029624790161415113106647570002327932551426285032014194895,5890273409659752172084027940261320419236612252665279100052056925223847829253906980426099200977645411957320012,48253119771932689793712356886620736874386327573833966387626450331433761417248005983650604654408871216954107603413,48253119771932689793712356886620751699393798757150941368966324271259927226786305457533487235753246286050731600381,7077496143100620276499420901997031476848571937103486205468753030490623]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 587494432402161494271266213456459395391731002358089944858674611845301950950111513457552948777428903593840907558426669460897314664131895466793253648650634383607097310637910011182796758688371050696198833665082018307629394362822413145847414266098659368365685093259079719591630315402148977676963645983312050665317574358648919213047376003329956280258194700274914705596009705180207390374280023716945660254697715682093487907810627256626666865331280855245918056398777444249318206174012939209101024431560293350497688791789457570916386386846907186303942971294259338176527273270817096613730600387969412976834374760341639393807899267981717425977138330007775686838887306901764608094179971845750899672200508078600995406207006845201623206145981490823557326022305640710428242128596699628426612900181816073020565336582383005165571328728620952900651619390386991611397734194908258324153286086761251690978125314923250311589656507247816786643776028688291737054736426600549641046303107486126166131307151082797781140622939211864205418418052984408473914206545583338880927908824465744972096169643867473079742129904457738288539512608471812889026885855252549720980851819735630521503516263412711256468407188306056843006084590951682413445504246352002400674256625252935626709800931680125192127754973698418470919122784322482003267618536817254029054518264327530328560320428926297182162767174262067314730386542396097142903527468395696843345175914688226332307250665173939689597586827097717963427513346327314579525421526500111763757849649976348872974568329504917328730483738260058252736657715061451567165034162298197392270933403061629480903155311670271711095568003490405371160268392324321435890403149648218164400577271770252527742771197886163425460939850954823338739885656555582687529513528750104550662593230871419669992492949677237384172157574180713949162487368704059904709003223452094780624957227354430886814337349250513649565025400217820865586627828832441500434893663843538675658406307861299499286257352606694785204850620321258890689425791872727473286000380178809825960439721176297314312016877174976676257373823715735808622884927292305932834795923342627109271604937700009205753168074311198447833092311269666882477365145481136884363569555681015414049926589145698299814175517923872427822887587421486897495134982220254833581101787853148420948057773992373123494090083275875758222135268611615506873079273120782460324140722772355390470270270282632004544235203416982401434372963506036822066808992513694540951917885213766199341299301343187053455004890601035331522852247690671338786297229998688906929506928986777041912347175353797675947511845670163823493515281222259279254841765221278890477980925362548454297317333898070109134882642892388040293906780427426967905037879444068841484754555927752172847342588463438632109322865355005161560427979776790388581325735724632)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1307903432148316762902779117967374404518323349540099269077155179424316345427547763860310174385,44284732283451430598135473541199763564255127210453222942830179631081204404,40888090232353948791050945734542970680585850469004478326461205876961075920266628073516556503758289763597428042424,493046627258064203845462932287302498219048752424771932330394152968504455998138,384490660066708096984980899815749461927611949359695041246618002762533331282622,568963797248530267438181193925154482929606846456491711929179526860917528778037045769835749070037904894661,116206172975353772305161629014747392835487914960760230998382172531982505519490590817878481948251794121,29856905399157844589162622336019152,29939322512140481817058110910048994,100895417901872689016797862412418213542020163757670259013552836084665400008478225040160615758517349093,3383855108783603861624132932571206429733210646786748218297151768505062,100895417901872689016797862412418213542020163757670259013552836084665400008490315036460716577316252418,826535263452141068425608088882530005336229181502834761839024833205578956869453619529881244038112601025507,826535263452141068425608088882530005336234118820073833290496187093731043751701243040755359466466159209469,29940322884971164628216935311485951]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 132360402533381188829204035740789702051328396725689296507625413079827594910311814100176953760138590421344424881974267019183654708812472234921712288987335650673258236684459082370976593310561100591727435815621601155321880738547735961927851971517811878099745629297581704785409829636964783817279238018611598055872157642967033395254623810334256809553059508858062332853995847980864984878677014694913960395491649982936688726067460408594891660256521468066503263678816369959820490199383358969271804116937253016511139538782129593366615592511514337864123957850401825218826669957381370527298830568290419593134977107161385832903266767102040802647318744433061975888557677555125357077704732407116007657529674030989921866177335675847579325882300643930869091012248572124431126011794001774197384032374698229345904259429038167779204605292593322450428116317144949266935339566594338774032611964031430015967257193440226232420244462784036075926279569129167094394487604349251603223497609711781458998304772982873451841959418067110772287819757888494995124713263870617887994129117388321554910047708098925520861529702392795868937916406424552948482872721492106235390766066754564605503130751137722653971353871704086692169390815029808486265502968631663942789186497612023669600692020738180059345585496943624006904310612673118905459743471534392125423859094800400024846298918306443140582843912363618272859959472461937933565718805665215624698263347353689338687260634544024125853910537052657737077410696169302243820519143149013985923106515878228469996029151968057830610089901316414733520713651132241682798644353529202259395609181818038723158636905130714396167872190617576234345031524733625078199019992855627157249167457044444064721062079925216515618347166910141413162848753616427057325158125864159153376520459423846205768861806046257684819802553850247727677041645080857901922636495482762093954127205856501682655958299265195314941096981570626624467982406317436044860618298765306928704538222706273870346352880594073700632746631143606728081705787422707968300811523084550996339737761527096668788852287362671813333200819374981652418145923196046611365608456896302914406048780273472314118491041834719651916886214014848248824860490492583301034460284200154793540227037814714751459682441702567362124812956286063375815027204086542816036717970749416430358592450299153431703091250518386182507302263355511302438834504670008084687922446938092614600663818499825150355029258434423798212386599074316832494951583481888100616650680376382347830483843473056596845789818355556556877551162457392886814105213768274546493635332141511178343895927973595652638802176422726803669817267870970773314306919274566156611100358563466937668571734001464299582604043345285670886733162226710483626980218106694374607601939443683904290952874370814693723279969921231403895773539720220081409389)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [12316335193099693483495832814015895207766133271199982789740336436116381836972439580097729536306306,109371014460406860041490143434422878365444683631080112576574808743816012147430385901915049559476153475,2964507287122915953327809981004391442805435846397401785306948095667978587330849935,184143587934320460986080286045427301342752047996654324809876615875256832064832718646094988430913526796781734620029973116437507238,24285243696110927489661424988769257218337831714482227009071961366815318306435856084166,69453588531314729911887352774066709341993023249083460929078077187751190146382877721769401364676455668,126335341576692802020200152792707428923319101577554878662369042893808604305961454092430669,233962301564946962457776901598420675923,8478221256264005116197186617928065108035997389976584333973815807696594702210075108671643306798453,4660951427059959950853580340634865524159352772727333839440968204968557287608796981527024122105675935224278390,4660951427059959950853580340634865524159352772727333839440968204968557286279244467188449822475085718923357559,27720716303980691516755384428611818771563414362249510735398573792055012728,27720716322081844249055248013669808015478897853035551083490620836202950009,3383876501950645398790770250620789501212003694135935912740584873536890,413068250584025810002080507542842811278890716392619330562182884731,413070460320011061121309420056470605585395774663055666291072576892,568963797248530267438181193925154482929606846456491711929180641936292403798926474574270588158871508987261,4660951427059959950853580340634865524159352772727333839440968204968557286279163337550035215793389929918213502,568963797248530267438181193925154482929606846456491711929180641936292403798847246411756233744887371115903,568963797248530267438181193925154482929606846456491711929180641936292403230939777509509551950754929028481,1200572635395834371588700949737459978630094886082575630750739627724063143613264482466754267435335187279234,408845420167892332245128017722774524645744703876371412951360988432106488517061297975555015280772953081397991255944579,17756427175210761349595653721916469954216603995764807307928277864136759470284555898984513113533828,22478465324013728147714878667654691718320808404449402192460622760832633347652061126090646205711896546935905351787914283036037,8478221256264005116197186617928065105223757720835383414166860682679924440615509704336693256105350,8478221256264005116197186617928065105223757720835383414166860682679904635993470791359689677450631,568963797248530267438181193925154482929608492764567119072383814083075840610150385976069794445497888517512,824295518709963264215050646601961561058107536005600112304125067231846543460695026167081726761894752136585,69453588531314729911887352774066709341993023249083460928854922712514346774661516387881027335943728522,69453588531314729911887352774066709341993023249083460928854922712514022166973756542953756992378875275,69453588531314729911887352774066709341993023249083460928854922712514346764757996073597985136750734734,3712296990905360270402571089361322308213071175911561781249786467019236694244802592258740505465727156204302348852840738191,69453588531314729911887352774066709341993023249083460928854922712514509033935927011591311519146683792,568963797248530267438181193925154482929606846456491711929180641936292403798926474574270498082480915066257,69453588531314729911887352774066709341993023249083460928854922712514022166973756542953756992378875282,824295518709963264215050646601961561058107536005600112304124844213505522412993579979070922748679084420499,69453588531314729911887352774066709341993023249083460928854922712514022246201919057218094585922825620,413068853381966802131033878094378264422793252460061883498237275541,69453588531314729911887352774066709341993023249083460928855058830113818753773200793703477922823777686,69453588531314729911887352774066709341993023249083460928854922712513291980414938644472640239067835799,69453588531314729911887352774066709341993023298129307470897716092334321270731957879878490164614507928,6752628889272019060449694896963269108188016934957876119995392550763325000308867227152079145916572922712010137,143546807035141421542061655841211803170258396681273740950541988599856410618954665297869646593360244122,655096535529148692096056434195037938747980839047620733217766291359896679015643772242470123048970792355491207106899355,1191613656427123154746471180615186201517608304093637041590605731081274839822170620631643634583722090671517,3764864017182639829162090655130152590391169240070122405463532490126858293202922910,69453588531314729911887352774066709341993023249083460928854922712513941096760091337443036422513733023,69453588531314729911887352774066709341993023249083460928854922712514265565792520677281886558587301280,6752628889272019060449694896963269108188016934957876119995392550763423001630540457429556597713421487931764129,568963797248530267438181193923342802066633234870083961432833810154652543880819800502573248422818309320098,568963797248530267438181193925154482929606846456491711929180641936292403474378212773490665356512716762531,568963797248530267438181193925154482929608492764567119072384260244986446436201016955206448668491716341157,568963797248530267438181193925154482929606846456491711929180641936292403798837342891442040779078772043174,69453588531314729911887352774066709341993023249083460928854922712514346774671187794437944369341377959,69453588531314729911887352774066709341993023249083460928854922712514265555889000362998844359394307496,655114873004721513486894924979549058735701668436686305454336608099296011379888927789293194907762324399755739506257321,4660951427059959950853580340634865524159352772727333839440968206083632661153940748931913002021997205260447146,44284732283451631637039487420149588609977097681352653415326313399369084334,69453588531314729911887352774066709341993023249083460928854922712513778787962033037191711824556436911,45397291991279708588598735052651114703479847432118070032318741980956185480525002747342778079405563187188648226225,394444524505659450765187225359797636074159536752444455867415667158014613532083,13384328711060148524693343667100671265067804303424892283495029628521124027616101697189172524199406,13384328711060148524693343667100671265067485532378309174713857239621774160177935892656916883680767]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 8613315350446953233301963553644763255637453607187986197967392864284098441779201503334529819138811783462756122989523405987850629739353317879860320268278033849908673765532331524359200202912393003654563543239052821960457945992436312716578591279117166111623441547253355382254795069210093358502623930943337318316889757294262958461103822219482298679496635951201184087475403554200322391614351290381129619746314642909684131064520951267094814536863265516013165238965010244962118127289218317108708432079532219545192049124429163602150459517213491828121343547990056657931199518136423321673813819544300995188809569189875502171364833962803442206714467870148968160246341175417850757519944727305216700430714672391744812442728310190399242960112082932292220356821523243282368347636991987637430786707646119716448156050837761634813678734382393134382078297150292386550920534487904100323923754978655337395092934153321927967735534243845946121577288963455434475998268049139241999776101208202547515990047929061022339575481752768089338138560613704174165877966048950043470613076388991148996564848753070212911255986501540160009617928895299262836710267079328638740227226590159126224636111074342519485712813671534499468258022207916177571795190773722230311705625324738244326871173234057679160872640772188101161804450888599768443091162253878499859850760974737383370384589174530752332924728522517113619654079935309160522817419790388862243381383614383692150187842041356412846133376168587129237131378190277906916920874836983894225805077004695098825791378906536202217813272198198793442102243085835532530106472729876813092296941312839773497660248933113534530609757011384349975505607876601534007386907384156551396204525026842550090212081462857067644331330668238704331232704962613142249963672660363122527166041596228798664939596878726492029295100139178697381707548797447680320342186873137641754223182136008271116832024896387549016458117640555985536732300618900147750805877149405700003844859395170993102698015046561880769540889689441313088193534663083517763492037323281547268517746986590314095078364858474144810667260118373981484386367350816933812346146607925511829916449349259565567999924290995520128006415839716821813117556447228389640907645224845744069478621677544884846881258752012557072283488258683670809200603242699200574958894751029366178465446459278747265031877470717555008896924064180031163040724566884203779319059846424677231009363779109124670157116145813385619921672178315931401981049833079544170098431284267404383451393191632273481838533546772435552353049344924297543996456050507498846160263001248342912624295758495124037805044449481108133398234504802471537430705947264812522488792521875393245648535186475726970690042659481179716697637684858162759887609708885989347044616311594827778772042124776237919874995459800156883480180356663939156767074615229456291888686351049279534078649276188868669535746450821372015686425267036426808827678753540909511262369771559404612686568133368870643284697991965304054111458143427295000172797110129090948616290165310710648697912536756141292737979921892891030270796758476133685041799741890604042406837177533788959818148)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1219686991570862150468904776200124986568213,493046627258064205452499071230704309426503629712696390302239372119535156211223,3031183625776232646553439757541117085059538365804430709080916161617510355852078732,3238683049689503268752478962676685815932598178325258599839624152159690684166844047,8478221256264005116227039707835049803550826345607255562036330554733659122784202194147640317423413,4660951427059959950870986896846575631838048114360263507643965093612396279213569610715694061155289030230912823,38182514090475191917392530150480818385673883261171890857468636571251991740080878609427410971058648252334731276090,568963797248530267440306017681466751933355480902065192551728622724347093313755139710763225184812237172539,55317535860916380143203900595923100534277670348343175674806711194155719028883682776957855813891704979486148767548,20991059110099217201219129675649161426148459971591052527015576503671189157920484883665194472595490665298864438653429674520382,19536142111303805924974425677591462576559380176940551920286955688791208803414686137712891262828494173512940084586946029188266715097706303,4660951427059959950870491273489922466656107933499429426198804601101864436710821497863167807827856443945627456,568963797248530267440245324103591616916502330480902419831598411247255263655273208419148975842076964007745,568963797248530267438181193925154483104853082614718241355845877083478354097615289286576862502201849917250,38182514090475191917404754356481703411217418788845019836133143752479788267624459545857883338908450838130288865091,4660951427059959950853580340634865525594956452779771833187089425959884484708889375491021464278002486871174980,568963797248530267439881058861292373699091848208114945038185089734295110312553036379855185371984881102661,312791155429172772188447753430464570270915243928993979053767074462207421474904866777035382538838200010402652653465416,38182514090475191917392530150480818385673883261171890857468636571251991740080878609427410971058648247935342587721,312791155429172772188414480490297921313057361857932716712566806472891147905237888593846766229090332034971457424568138,4660951427059959950870988596711507246379179299504122723410087028337019543959639984327221837015692837134643019,568963797248530267440306017681466199766666399028733779545329104381906034489810061538826992593207409356621,2562385145275783349758194540484516775652888181030928340082547005265635811849508921413749476446783004325306170873382809423,312791155429172772188381105692364333856605629652168856625907137401868340102661492703217894223054360162757034442338145,2009195923619695797481118099192579616616292,568963797248530267438302640386358416662265893592739026985129838631336585156168748310446988403796449800041,8478221256264005116197186617928065105223757720835383414166860682679904633574881138252294870118250,3560993287111205470227419575376770831201564977112974466044865020126232812670315577652001156913661897828598194581970988911,63885019202875323758544742722850690990200777585145566866265095706330218355053988459576428695804181027835032481662,5729357303182901394126838937713609942055083379587281448911761092390784,1731606915225889866130972340922763836912630721341971024843441595126198202638166867401594122114,69453588531314729911887352774066709341993023249083460928854922712513291980414937906566833100235583363,3644641772358009209633389457285,4660951427059959950870489695056622525779987099527878976974317740601347080918838118081609378628547473639059336,4605894022354724747403882106718407110528734034093181570632743359513158713681476834083432041961960684374994826,29856964829951874227634466380623790,1034939118196289687038770990436041333848919245078732094281702700648878178959443121602128097199,233962301564917944548577176365174402993,38182514099435538018138931719516347668681114935535458003181124037918869189117941745182984510144251109538281926578,568963797248530267439881058861291821532387956392033136096776794291512288061151138786225836900966021050292,312791155429172772187513246878043171224830117821134344446344855383012789549814818105258616010406393955608923740417988,4660951427059959950857061846227097082508126518001941837232933916844210576791532830744271604501053927411789776,4660951427059959950857061846227097082508059111552452213262685919669340695284312659798939810641750022584119258,568963797248530267438606182400768686829597059515680201814292714803386315342323322729362769840532694872036,38182514090475191917421050644292379299906020255324244284783240174318268252510595499370207637762320918859751731179,2657175472990894876903188080978325397341657782299558804416401715735152843234439932421292592411334766733224246344855141918931271609466584694050295029993067748986222691856383]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 7147123689443084585767137864688447482250639262622687240020905055626110777758833700793403170733663926689879979490510861358320053028444911351707987515341992625782320246846017167925925536650646648004286593721807484179799689705064988225353985831231297577138669591638699666236218624312887616582092831486716949223988831607033033317834493829636937792661469316587223184500356829120233486262510644198948882664390536147138829783776904650385056475936315602433570050324278022722045421669329265162214554661067651067171261891987917511208607991878648651852446177711960993597583441469055806255356286206629350494119348660590903552477887513184665877380513927574952308318945201320294982539643455632030483945379412551935252142746905478560410588742260335354483142032695267471449819061004095918413788397684699270324779897492455268464881299975990990816753102435082250605506770443616695562275646627852417007324204125271040460943833033963088441756000501737363816309396950732388469811464056898872104685031806726046398926423780350630710418170342956657081614328284180841155314053475689260249279812070622239091694523400191479549286260247531293115090147183184760695609987239262095908856127378164921673773726122397031521948159324526885539326464340437686850825716033426649488242062503331592460808022630503705123404377771663250837309563739918812860327250288559436598848083917571542442379254705797598345516743544772861757770672215950851168023809254604864973082331044914395794717320244846015755709224074406330519359108271234149066185562780573244829580381420489061065750320334412278056194155764230270201053135087666910886873996200488798285182794394194407391755101703863986125488071219005711074532899244206910969308760965000792404368594712953441657918004325077119994990904496505635940587476643932478008627637037729641760088432415851549663763419688735994682491709465109177733766885804360780701719965465607220538055521851544843276933242371078458317655781018291424643368479805085825878515840038872495092192511148576427497728571023926385054536842685088251024462540855527473493100578837589529511663592609426805734461535117541122978926393659673978274357316379331413725017231891097063258317352356460598138032663511345280225246017289753699145302190449512436617649983716712773159974290494135907846755838718447275265311342074932099351216860223782108384928301642931090643704147729424121304534747290906047244769027627592923279503417381168471904133522748149776773229361792083371073200071790275056028384052540680690529761298477993725458309342871164421826086154893117856613632514129175161524843303383813917243285569190352903526345870436337341030876591717750348784956922726016845813661529412142355706889869592740220028216402644821157425627489284408030607186520984607860210925274784158859060332337791403563641784441974777736983010501656406129600148816519488600304439970732032290485905173857621991293610243590525196751798488067134827471423095391861048751578910384555122305115518924657429994036936519900308165275789140438896098498283500022147258133596791644914172709587705982621940755173909410569974384439267200896724799417518912485559143756403706110)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [8478221256264005116203519439708719951355413489277365830753635088611603712367811645935725309964394,4660951427059959950853580340634865525594956452779771833187089425201659147959091627127369503303057647184490619,1034939118196289687035789382071297010062141033412792243460919642987723643210452169866134794364,976598161178053950532957018111984268306683674923531698740028628865585775691521320333913051531122411942023,69453588531314729911887352774066709341993023249083460928854949939756403994043770628130846561838149768,65538393181151383761095473085679699273919130187316066515774231532144424829319268317625425824950843787494421541002,115932766634755895996858825175176429767901394641917553696964039464147953467512350100244736624891637917,568963797248530267438666890803650740863066584512950187025554488827193841943861832491600955525080560021666,949721224271920300006267495844092011382519667270961530294407283237063942166734500750726524988150765432997,115932766634755895996858824270550732583267665588866186335940221654618313602445673587067670179149361323,523346077309954652229998434602892521234931712031546465214381973872332203977526034377212682031654499151601156292194485,1408686132027344662874238413383986185641120482052989962315914909627360100168242378399084087193275742854616298148200540512187343548598,568963797248530267438181193923343022976442807922586436166542849652555430404584041255178688815259361325313,670511014593912122617467304704767452271568496432886034,14185323849530489805591477800819670176685062856810037696740524573725692759619697708810858282463511,12316335193099693483495833807921312076407696399747966523036863166881250499561637227540766456394008,8478221256264005116205328691103053016908906785918126579313842432122004337717709329413522635993369,8478221256264005116205328691103053016908906785918126579313842432122004337717709473548503800197402,11381840864884295322448011811472133026269013171216930936185032463459029369532606986905720543359259,11782338434119465962897078381378924047757020269158803330550102764925695568116477090035025934659868,15253317367490944846788988653904446233986415117988364081714045377636802622510017983822339325931805,8478221256264005116205328691103053016908906785918126579313842434069185008489724167670358698209568,69453588531314729911887352774066709350221349602797324484518776469585653191777577399341360592420188449,568963797248530267438727599206532794896529525884881197663846053666358884082443866543859046843913970233635,69453588531314729912183784142563045646238129224498529746919884857508667094440341253297355620419219754,1034939118196289687035789382071297009915009487406663014424665610678689623946022834745131512165,38182514090475191917392530150480818373913307445800850162953852889566220773326528958936846417635705172862294929837,1408686131035609393668937426802512783548942823474981448102336072605775935722054083284178829646069103828304258913784338682930754859446,312791155429172772188581281138713295833870138997702772710139457623118562145567801978725458273047462631435140113478114,28198866427176697264904482375945373475525300766608346114680318301216260762924352840954222106186819239899603264046131812226369893090721445049279759967056075345593906593802596863]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 14071627647473979112729975190281378144620683630246058577164340575391084784162934695559133024943266550295760004845820835740746655662016843115806895379846086725571534831102242840366940707072964901332527411363724065243471920209260116886238461571012764683775728635310004271789230194041856540218014633022956407239689523642268960528285394838286686327370547435740859722388575514147383197732581774670892825107961754336322189310237817698840558429650854796223929007345261408620868078872325665646386698418919219957759068418647622034109774613472179221844884323324414107430708671645346695998710926399913182246456146662791126510532821769591374999483753802421086021520491995031357531691339041551590512291045056358836719810887631104792801688106386119394310731604044217494540152320440546387941407156471371378198056577951529133618710443782552267825378347902207570348992797873188060048574671962206374357558113364783295174583077369305722433804019668631688719226751238216922870528262431622903203475173143228754710486509041782399135999087337997250709173724553533321394684394432159448298721024927411052294552048054033027568350314259106053729315619327287301718430137030421552398188587704382548073021188832104374887237415648485670373470517390029753501181587948867790632819423454929767982056336390231782866943129445093428260941928408128183761383307676417371669487485799354774838939910730595269781760562770182693788529165952628205862762237814765388398873784048346221783192871985799592935279247061659232749091065372719232089084519005742518592814114062103412237587441669037604735378673146774038675170494996104809199121930711873233242475321209313990739461969407421239246957198985993213667859245567759481242937408949988614486344260285722502680191598961336323797905807708880622584204078141043445337952809360507339329340499678066203055936648817545649068635133049537117936054638916064986932525533542034040180925245174174702056751784359288716580809409564666854822879836626210243983974546190549194493755246596916316818369419560003714586892432973598499697582096914939792777228859472422258750040859132741264966326178262401634390652655862451429326506832636457017387858807790853104744317962559264280425741117295694375878490663732007792971981814743996382986162143094374258289945202833523200283536147528807555556095493229615936909522973535925306721978968649151947100720283927622893475491717721500376461306698003419608088395116537913432962573882668235788133259048062083024651508169873476612113802815555506588774384749292515209590328604815881881196278437993740660576329502852216067736754506283556530499513298868804733937842518316825843127774237207962016020103664429157540912634647535359100928381021982795737205815948497032461223090234110400630824852507538391742868795539617527607715636811800428874713768443435699973542425953556518254863706289320249449788559258207848714417753421494954219147988624658521079311226428970525785076304351116022113385185352596362224930166409543413592781053180355448244251312124447622212369368153930152560522452234455513046400659187422355062226127432615181276049929463178338444536949035735832024771553796268172109846008290517659986268311044631490201426924514925484761782922464936052638705827728)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [126335341576695518436986008553625123280640806568196168753010938803550979485598490569061011]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 148 s17 12800 (Replay.Compact.unpack 148 12800 578369721189078077903549382203625016910270588519949272399919262457303434940558677271446200866420967483265303699850152318658682575930134921841153258435797037166128798502619042787237481050179958108192622762188759535624036817446733005258635573714086424099730504642484579643470255425080705239078437807522358700438161134685017427880895434898240557435489177527523585781008876891848098274795825874104872365768241618673557132923725475380192308134914575672813744500153502891019999632765926754118843589514462084703531132920939410976400927126527245329538905839553820258366562040945187182569358174322700534834880896662886203510212445964016380401947242991839866961892758764743098724775355318841096616583793515131931865326559131838104173372627047237045295632479150823250925630931754833074019910705456421648114371541086110117)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566532242381046757798897841419813382727252925183164483350889888189373480968 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 12947
  rw [show get s18 12947 = 32566532242381046757798897841419813382727252925183164483350889888189373480968 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566532242381046757798897841419813382727252925183164483350889888189373480968)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b116 : f 116 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566532242381046757798897841419813382727252925183164483350889888189373480968 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566532242381046757798897841419813382727252925183164483350889888189373480968 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=72 ∨ z.val=99 ∨ z.val=113 ∨ z.val=121 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=232 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b49,b56,b60,b61,b63,b65,b76,b77,b84,b86,b112,b113,b116,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b116 : total t p u 116 = false := by
    have eq : total t p u 116 = true ↔ (∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 51 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 51 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b49 b56 b60 b61 b63 b65 b76 b77 b84 b86 b112 b113 b116 b125 b127

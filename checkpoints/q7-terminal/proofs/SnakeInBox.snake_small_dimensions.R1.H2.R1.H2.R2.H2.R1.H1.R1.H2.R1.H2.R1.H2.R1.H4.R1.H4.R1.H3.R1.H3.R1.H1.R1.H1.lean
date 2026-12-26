import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72020360470531) (leaf 72022507954179)) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4342021) (.fork (leaf 8246941245443) (leaf 21441080778755)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4342023) (leaf 13745036271623))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 653673446877058986332691415044) (leaf 653673446876986924340606976004))) (.fork (leaf 18143619719177) (.fork (leaf 4227337) (leaf 4342025))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 61028197326863))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 18143082831881))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44532435656713) (leaf 79716807745545)) (.fork (leaf 79720028971017) (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 40, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040142857783157604356) (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4325653) (.fork (leaf 47830836387863) (leaf 47830433718279))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 2, 26, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733882083300511727622)) (.fork (leaf 65426780774423) (.fork (leaf 4325655) (leaf 18143619751945)))) (.fork (.fork (leaf 48930482233365) (.fork (leaf 84114854322197) (leaf 84114317418505))) (.fork (leaf 84114854322185) (.fork (leaf 84118612484121) (leaf 693273020434023940974270644232))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953378329) (leaf 4276505)) (.fork (leaf 85216110813211) (.fork (leaf 85218258296859) (leaf 85216110829595)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524)))) (.fork (.fork (leaf 4325661) (.fork (leaf 18144022454287) (leaf 34636831121435))) (.fork (leaf 708149458509379421723259224078) (.fork (leaf 4325663) (leaf 18144022437905))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 713101823203226734181224775704) (leaf 713101823203087120943374598160))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227361) (leaf 4292897)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528894341157))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4374821)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 31339772715047))) (.fork (leaf 34638307647527) (.fork (leaf 22542605918217) (leaf 57727112241189))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 57728185999397) (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)))) (.fork (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 32438747504683)))) (.fork (.fork (leaf 58827026571307) (leaf 58827831877675)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4210987) (leaf 4243755))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4358443) (.fork (leaf 4374827) (leaf 95111044505643)))) (.fork (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773))) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111044505613))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4227373) (leaf 4243757))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292909) (leaf 4309293)) (.fork (leaf 4358445) (.fork (leaf 4374829) (leaf 34637770743847)))) (.fork (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61027123585063))) (.fork (leaf 96211495673871) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)))) (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4358447) (.fork (leaf 26941189365801) (leaf 35737416622125))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361)))) (.fork (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 63225878470707))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 57] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 757673105447744465411428859922)) (.fork (leaf 31339772813363) (.fork (leaf 4210995) (leaf 4358451)))) (.fork (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4374837)))) (.fork (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715))) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 4210999) (leaf 35737953558581)))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 31339772715033))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 34638576050203)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 32439015923739) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 35738222026797) (leaf 33539064504365))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 787387293610801321311109234718) (leaf 4211007)))) (.fork (.fork (leaf 4292927) (.fork (leaf 4358463) (leaf 35738356260897))) (.fork (leaf 35738356228129) (.fork (leaf 70922862583865) (leaf 35738356162593))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70922862583841) (leaf 70922862534689)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 51132995575877) (leaf 4227397))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 50033081294923)))) (.fork (.fork (leaf 58829174317131) (.fork (leaf 58829979623499) (leaf 817101480593356630685620125706))) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4342091))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 51, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 45, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)))) (.fork (.fork (leaf 822053845287203943693542834244) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391245) (leaf 61028331806791)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 52232104534031)))) (.fork (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 62127843434513)))) (.fork (.fork (leaf 62127843418129) (.fork (leaf 831958574674898568059919335440) (leaf 4342097))) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 48934106603603) (leaf 4391251))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64327135158341) (leaf 46734814781461)) (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 4325717) (leaf 4342101)) (.fork (leaf 4391253) (.fork (leaf 65427317907479) (leaf 846815668756404478286534066198))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 846815668756404478836625522758) (leaf 4260183)))) (.fork (.fork (leaf 4391255) (.fork (leaf 48934106603545) (leaf 851768033450251791294456725528))) (.fork (leaf 4391257) (.fork (leaf 51133398212635) (leaf 67626206978075))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 68725718605901) (.fork (leaf 68725987057741) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 52232909938767) (leaf 52232641437727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4366867) (leaf 124801482793059)) (.fork (leaf 124801751228515) (.fork (leaf 124802288099427) (leaf 124801348558915)))) (.fork (.fork (leaf 124801751244899) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328209031237) (leaf 55531981545509))) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 61029942616163) (leaf 57731273482279))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4276583)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227497) (leaf 891386950410734484999132217384)))) (.fork (.fork (leaf 891386950410734484999266435112) (.fork (leaf 891386950410702958152473182248) (leaf 891386950410734484999266664520))) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309353) (leaf 4358505)) (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 61030076801067)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 58830516477995) (.fork (leaf 62129722712109) (leaf 59930564993069))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 61029808201775) (.fork (leaf 906244044492244896076461097006) (leaf 906244044492249402425136169038)))) (.fork (.fork (leaf 70927023743087) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4309359) (leaf 4358511))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391279) (leaf 62129856913489)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555315) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (leaf 68727329415221)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 921101138131064978430174593076) (leaf 4325749)) (.fork (leaf 65428660084791) (.fork (leaf 926053502972490749277473783862) (leaf 4211063)))) (.fork (.fork (leaf 4301323) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 68727732068443))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 43, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70926889607285))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4235779)))) (.fork (.fork (leaf 70927023841393) (.fork (leaf 70927023841345) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926084087873))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 960700713901814876047806603268) (leaf 4473221)))) (.fork (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 101716168220809))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 112711552868493) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113811198713999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 131405532487823) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 114908697059465) (leaf 79724190703633))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 99516339626117) (.fork (leaf 117110136348821) (leaf 117110136283269))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)) (.fork (leaf 134704470073493) (.fork (leaf 4473237) (leaf 118208171548823)))) (.fork (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 1010224360840251973481186525208))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010224360840251973481320841352)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 87421711769627) (leaf 102814874558491)) (.fork (leaf 120407194820635) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4555175)) (.fork (leaf 4571559) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (.fork (leaf 97318524280879) (leaf 131403384938639))) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [88, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 140203773124783) (leaf 4407727)))) (.fork (.fork (leaf 4489647) (leaf 4555183)) (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 132503030849709))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4555189) (leaf 4571573)))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 136901614182553) (leaf 103915996946589))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139100905971885) (leaf 140200551866543)) (.fork (leaf 140200551768223) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 117111747322053))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4473285)) (.fork (leaf 4506053) (.fork (leaf 4587973) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912858284231) (leaf 4407751)) (.fork (leaf 4587975) (.fork (leaf 114912455614661) (leaf 110514274869385)))) (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709622460617) (leaf 136904835801289)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977))) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4407755) (leaf 4538827))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131406606491847) (leaf 122609439662223)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 123710025113807) (leaf 4407759))) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (leaf 1148880899717676649354309533776)) (.fork (leaf 4587985) (.fork (leaf 134705007206597) (leaf 121510330671253))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121510330671189) (leaf 134704470204565)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 123709890961621) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (leaf 135804653068375) (.fork (leaf 1163737994057491022557568221270) (leaf 123709622509781))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043081)))) (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 122610379350171))) (.fork (leaf 138003542139035) (.fork (leaf 123709890978005) (leaf 123709890928845))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 1178595087880760525202285363292) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4587997) (.fork (leaf 140202833862875) (leaf 123710025162959))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960)))) (.fork (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 128108608643271) (.fork (leaf 135805726941411) (leaf 135805190037703)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 136905372803301))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 141303956250857) (leaf 131407411962059))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 140203907735787)))) (.fork (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773485231) (.fork (leaf 140203773452495) (leaf 140203773452463)))) (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 140204444672243))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 141304358969591) (.fork (leaf 136905775554793) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4588025) (.fork (leaf 140204578857083) (leaf 140204578791547))) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 139105067245789))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4465183) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204578693311)))) (.fork (.fork (leaf 140204310388959) (.fork (leaf 140204310257855) (leaf 1262776220732490710621275799678))) (.fork (leaf 4432411) (.fork (leaf 141304358969585) (leaf 141304358969569))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358904033) (leaf 141303956250849)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1302559) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875)))) (.fork (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1531963))) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1613893))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))) (.fork (leaf 2023543) (.fork (leaf 2072701) (leaf 2089087))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 96216998600721) (.fork (leaf 98416021889041) (leaf 99515533533201)))) (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 99516070404121) (.fork (leaf 117108256710681) (leaf 137998977949721))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 24 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 41 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98418035154991) (leaf 138000454344751)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 12885426187))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 19 0 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12886040640) (leaf 548875)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 9866182672) (leaf 9663963152))))) :=
  ⟨⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩,⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816))))) :=
  ⟨⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩,⟨(jointC h 7 0 35 0 (by decide)),⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 1204259) (.fork (leaf 11275493416) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13422977096))))) :=
  ⟨⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 11274616867)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 12885426211))))) :=
  ⟨⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩,⟨(jointC h 16 0 26 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12886237248) (leaf 548899)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 14228414548)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 95668786282536))))) :=
  ⟨⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 32 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 105564391079976) (.fork (leaf 109962437656616) (leaf 113260972589096)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 131952670539816) (leaf 98967723868206))) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 109962840309806))))) :=
  ⟨⟨⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩,⟨(jointC h 19 0 31 0 (by decide)),⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 41 0 (by decide)),⟨(jointC h 19 0 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 100067638165556)))) (.fork (.fork (leaf 105565196386356) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 116560312827956))))) :=
  ⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131953475846196) (leaf 105565330604086)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 131953610063926) (leaf 13087801408))) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))))) :=
  ⟨⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))))) :=
  ⟨⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩,⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131954818023496) (leaf 116562057658446)) (.fork (leaf 131955220676686) (.fork (leaf 131955623329876) (leaf 131955757547606)))) (.fork (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2433035))) (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2482187))))) :=
  ⟨⟨⟨(jointC h 35 0 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩,⟨(endpointC h 4 1 19 0 (by decide)),⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2727947) (leaf 3022859)))) (.fork (.fork (leaf 3121163) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481611))))) :=
  ⟨⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3580043) (.fork (leaf 3743883) (leaf 3793035)))) (.fork (.fork (leaf 3940491) (.fork (leaf 4071435) (leaf 4071563))) (.fork (leaf 4136971) (.fork (leaf 4137099) (leaf 19932512272))))) :=
  ⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩,⟨(endpointC h 4 0 59 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 20872036368) (.fork (leaf 21543125008) (leaf 22348431376)))) (.fork (.fork (leaf 24764350480) (leaf 25569656848)) (.fork (leaf 27448705040) (.fork (leaf 28522446864) (leaf 30669930512))))) :=
  ⟨⟨⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 26 0 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩,⟨(endpointC h 7 0 11 1 (by decide)),⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 2236563) (leaf 2433171)))) (.fork (.fork (leaf 2465939) (.fork (leaf 2531475) (leaf 2629779))) (.fork (leaf 2728083) (.fork (leaf 2810003) (leaf 3022995))))) :=
  ⟨⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 21 0 (by decide)),⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩,⟨(endpointC h 8 1 37 0 (by decide)),⟨(endpointC h 8 1 42 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3350675) (.fork (leaf 3481747) (leaf 3530899)))) (.fork (.fork (leaf 3580051) (leaf 3743891)) (.fork (leaf 3842195) (.fork (leaf 3858579) (leaf 3940499))))) :=
  ⟨⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 11 1 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 35 1 (by decide))⟩,⟨(endpointC h 8 1 41 1 (by decide)),⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2433059)))) (.fork (.fork (leaf 2433187) (.fork (leaf 2465827) (leaf 2482211))) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795))))) :=
  ⟨⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2727971) (leaf 2728099)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481763))) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3743907))))) :=
  ⟨⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 1 37 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 4136995) (leaf 4137123)))) (.fork (.fork (leaf 18322096168) (.fork (leaf 19932708904) (leaf 21543321640))) (.fork (leaf 22348628008) (.fork (leaf 22482845736) (leaf 24764547112))))) :=
  ⟨⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 0 59 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 7 0 (by decide)),⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩,⟨(endpointC h 19 0 37 0 (by decide)),⟨(endpointC h 19 0 38 0 (by decide)),(endpointC h 19 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569853480) (leaf 26912030760)) (.fork (leaf 28925296680) (.fork (leaf 30670127144) (leaf 32280739880)))) (.fork (.fork (leaf 33354481704) (leaf 33891352616)) (.fork (leaf 18322145326) (.fork (leaf 19932758062) (leaf 20201193518))))) :=
  ⟨⟨⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩,⟨(endpointC h 19 0 22 1 (by decide)),⟨(endpointC h 19 0 35 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 59 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543370798) (leaf 22348677166)) (.fork (leaf 23019765806) (.fork (leaf 24764596270) (leaf 25569902638)))) (.fork (.fork (leaf 26912079918) (.fork (leaf 27448950830) (leaf 28522692654))) (.fork (leaf 30670176302) (.fork (leaf 32280789038) (leaf 33354530862))))) :=
  ⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 37 0 (by decide))⟩,⟨(endpointC h 22 0 42 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩,⟨(endpointC h 22 0 35 1 (by decide)),⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891401774) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (leaf 22348726324) (leaf 22482944052)) (.fork (leaf 24764645428) (.fork (leaf 25569951796) (leaf 26912129076))))) :=
  ⟨⟨⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 38 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670225460) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 33891450932) (leaf 18322210870)))) (.fork (.fork (leaf 19932823606) (.fork (leaf 20201259062) (leaf 20335476790))) (.fork (leaf 21543436342) (.fork (leaf 22348742710) (leaf 24764661814))))) :=
  ⟨⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 21 0 (by decide)),(endpointC h 26 0 22 0 (by decide))⟩⟩,⟨(endpointC h 26 0 31 0 (by decide)),⟨(endpointC h 26 0 37 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 27449016374) (.fork (leaf 28522758198) (leaf 30670241846)))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 33891467318) (.fork (leaf 18322292800) (leaf 19932905536))))) :=
  ⟨⟨⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 11 1 (by decide)),⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 59 1 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20201340992) (leaf 20335558720)) (.fork (leaf 20738211904) (.fork (leaf 20872429632) (leaf 21543518272)))) (.fork (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 23019913280))) (.fork (leaf 23959437376) (.fork (leaf 24764743744) (leaf 25570050112))))) :=
  ⟨⟨⟨(endpointC h 31 0 21 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩,⟨(endpointC h 31 0 25 0 (by decide)),⟨(endpointC h 31 0 26 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩⟩,⟨(endpointC h 31 0 49 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 28522840128) (.fork (leaf 28925493312) (leaf 29328146496)))) (.fork (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 32280936512))) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 2236483))))) :=
  ⟨⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩,⟨(endpointC h 31 0 19 1 (by decide)),⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 35 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩,⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236611) (leaf 2433091)) (.fork (leaf 2433219) (.fork (leaf 2465859) (leaf 2482243)))) (.fork (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2629827))) (.fork (leaf 2728003) (.fork (leaf 2744387) (leaf 3022915))))) :=
  ⟨⟨⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩,⟨(endpointC h 32 1 19 0 (by decide)),⟨(endpointC h 32 0 21 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 25 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩,⟨(endpointC h 32 0 37 0 (by decide)),⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3121219) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481795)))) (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3743939) (.fork (leaf 3793091) (leaf 3940419))))) :=
  ⟨⟨⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 18322358344)))) (.fork (.fork (leaf 19127664712) (.fork (leaf 19932971080) (leaf 20201406536))) (.fork (leaf 20335624264) (.fork (leaf 20738277448) (leaf 20872495176))))) :=
  ⟨⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 13 0 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 21 0 (by decide))⟩⟩,⟨(endpointC h 35 0 22 0 (by decide)),⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543583816) (leaf 22348890184)) (.fork (leaf 23019978824) (.fork (leaf 24764809288) (leaf 25570115656)))) (.fork (.fork (leaf 26912292936) (leaf 27449163848)) (.fork (leaf 28522905672) (.fork (leaf 28925558856) (leaf 32281002056))))) :=
  ⟨⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 37 0 (by decide))⟩,⟨(endpointC h 35 0 42 0 (by decide)),⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 11 1 (by decide))⟩,⟨(endpointC h 35 0 19 1 (by decide)),⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354743880) (leaf 33891614792)) (.fork (leaf 34294267976) (.fork (leaf 18322407502) (leaf 19933020238)))) (.fork (.fork (leaf 20201455694) (.fork (leaf 20335673422) (leaf 20738326606))) (.fork (leaf 21543632974) (.fork (leaf 22348939342) (leaf 24764858446))))) :=
  ⟨⟨⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩,⟨(endpointC h 35 0 62 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 21 0 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 28522954830) (.fork (leaf 28925608014) (leaf 30670438478)))) (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 33891663950) (.fork (leaf 18322456660) (leaf 19933069396))))) :=
  ⟨⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 59 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543682132) (leaf 24764907604)) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 28523003988)))) (.fork (.fork (leaf 32281100372) (.fork (leaf 33354842196) (leaf 33891713108))) (.fork (leaf 18322473046) (.fork (leaf 26912407638) (leaf 33354858582))))) :=
  ⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 61 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 47 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322686064) (leaf 19127992432)) (.fork (leaf 19933298800) (.fork (leaf 20201734256) (leaf 20335951984)))) (.fork (.fork (leaf 20738605168) (.fork (leaf 20872822896) (leaf 21543911536))) (.fork (leaf 22349217904) (.fork (leaf 22483435632) (leaf 26912620656))))) :=
  ⟨⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 13 0 (by decide))⟩,⟨(endpointC h 55 0 19 0 (by decide)),⟨(endpointC h 55 0 21 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 26 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩,⟨(endpointC h 55 0 37 0 (by decide)),⟨(endpointC h 55 0 38 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449491568) (leaf 27717927024)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 29328539760)))) (.fork (.fork (leaf 30670717040) (.fork (leaf 31073370224) (leaf 32281329776))) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34294595696))))) :=
  ⟨⟨⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 13 1 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 35 1 (by decide)),⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72020360470531) (leaf 72022507954179)) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)))))) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4342021) (.fork (leaf 8246941245443) (leaf 21441080778755)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4342023) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 653673446877058986332691415044) (leaf 653673446876986924340606976004))) (.fork (leaf 18143619719177) (.fork (leaf 4227337) (leaf 4342025))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 61028197326863))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 18143082831881)))))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 79716807745545)) (.fork (leaf 79720028971017) (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040142857783157604356) (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4325653) (.fork (leaf 47830836387863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733882083300511727622)) (.fork (leaf 65426780774423) (.fork (leaf 4325655) (leaf 18143619751945)))) (.fork (.fork (leaf 48930482233365) (.fork (leaf 84114854322197) (leaf 84114317418505))) (.fork (leaf 84114854322185) (.fork (leaf 84118612484121) (leaf 693273020434023940974270644232)))))) (.fork (.fork (.fork (.fork (leaf 35737953378329) (leaf 4276505)) (.fork (leaf 85216110813211) (.fork (leaf 85218258296859) (leaf 85216110829595)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524)))) (.fork (.fork (leaf 4325661) (.fork (leaf 18144022454287) (leaf 34636831121435))) (.fork (leaf 708149458509379421723259224078) (.fork (leaf 4325663) (leaf 18144022437905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 713101823203226734181224775704) (leaf 713101823203087120943374598160))))) (.fork (.fork (.fork (leaf 4227361) (leaf 4292897)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528894341157)))))) (.fork (.fork (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4374821)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 31339772715047))) (.fork (leaf 34638307647527) (.fork (leaf 22542605918217) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 57728185999397) (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)))) (.fork (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 32438747504683)))) (.fork (.fork (leaf 58827026571307) (leaf 58827831877675)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4210987) (leaf 4243755))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4358443) (.fork (leaf 4374827) (leaf 95111044505643)))) (.fork (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773))) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111044505613)))))) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4292909) (leaf 4309293)) (.fork (leaf 4358445) (.fork (leaf 4374829) (leaf 34637770743847)))) (.fork (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61027123585063))) (.fork (leaf 96211495673871) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)))) (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4358447) (.fork (leaf 26941189365801) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361)))) (.fork (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 63225878470707)))))) (.fork (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 757673105447744465411428859922)) (.fork (leaf 31339772813363) (.fork (leaf 4210995) (leaf 4358451)))) (.fork (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4374837)))) (.fork (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715))) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 4210999) (leaf 35737953558581)))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 31339772715033))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 34638576050203)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 32439015923739) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 35738222026797) (leaf 33539064504365)))))) (.fork (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 787387293610801321311109234718) (leaf 4211007)))) (.fork (.fork (leaf 4292927) (.fork (leaf 4358463) (leaf 35738356260897))) (.fork (leaf 35738356228129) (.fork (leaf 70922862583865) (leaf 35738356162593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70922862583841) (leaf 70922862534689)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 51132995575877) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 50033081294923)))) (.fork (.fork (leaf 58829174317131) (.fork (leaf 58829979623499) (leaf 817101480593356630685620125706))) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4342091))))) (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)))) (.fork (.fork (leaf 822053845287203943693542834244) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391245) (leaf 61028331806791)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 52232104534031)))) (.fork (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))))) (.fork (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 62127843434513)))) (.fork (.fork (leaf 62127843418129) (.fork (leaf 831958574674898568059919335440) (leaf 4342097))) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 48934106603603) (leaf 4391251)))))) (.fork (.fork (.fork (.fork (leaf 64327135158341) (leaf 46734814781461)) (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 4325717) (leaf 4342101)) (.fork (leaf 4391253) (.fork (leaf 65427317907479) (leaf 846815668756404478286534066198))))) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 846815668756404478836625522758) (leaf 4260183)))) (.fork (.fork (leaf 4391255) (.fork (leaf 48934106603545) (leaf 851768033450251791294456725528))) (.fork (leaf 4391257) (.fork (leaf 51133398212635) (leaf 67626206978075))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 68725718605901) (.fork (leaf 68725987057741) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 52232909938767) (leaf 52232641437727))))) (.fork (.fork (.fork (leaf 4366867) (leaf 124801482793059)) (.fork (leaf 124801751228515) (.fork (leaf 124802288099427) (leaf 124801348558915)))) (.fork (.fork (leaf 124801751244899) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328209031237) (leaf 55531981545509))) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 61029942616163) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4276583)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227497) (leaf 891386950410734484999132217384)))) (.fork (.fork (leaf 891386950410734484999266435112) (.fork (leaf 891386950410702958152473182248) (leaf 891386950410734484999266664520))) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309353) (leaf 4358505)) (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 61030076801067)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 58830516477995) (.fork (leaf 62129722712109) (leaf 59930564993069))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))))) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 61029808201775) (.fork (leaf 906244044492244896076461097006) (leaf 906244044492249402425136169038)))) (.fork (.fork (leaf 70927023743087) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4309359) (leaf 4358511))))) (.fork (.fork (.fork (leaf 4391279) (leaf 62129856913489)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555315) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (leaf 68727329415221)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 921101138131064978430174593076) (leaf 4325749)) (.fork (leaf 65428660084791) (.fork (leaf 926053502972490749277473783862) (leaf 4211063)))) (.fork (.fork (leaf 4301323) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 68727732068443)))))) (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70926889607285))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4235779)))) (.fork (.fork (leaf 70927023841393) (.fork (leaf 70927023841345) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926084087873))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 960700713901814876047806603268) (leaf 4473221)))) (.fork (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 101716168220809))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 112711552868493) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 131405532487823) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 114908697059465) (leaf 79724190703633))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 99516339626117) (.fork (leaf 117110136348821) (leaf 117110136283269)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)) (.fork (leaf 134704470073493) (.fork (leaf 4473237) (leaf 118208171548823)))) (.fork (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010224360840251973481320841352)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545)))))) (.fork (.fork (.fork (.fork (leaf 87421711769627) (leaf 102814874558491)) (.fork (leaf 120407194820635) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4555175)) (.fork (leaf 4571559) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))))) (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (.fork (leaf 97318524280879) (leaf 131403384938639))) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 140203773124783) (leaf 4407727)))) (.fork (.fork (leaf 4489647) (leaf 4555183)) (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)))))) (.fork (.fork (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4555189) (leaf 4571573)))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 136901614182553) (leaf 103915996946589))))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 140200551866543)) (.fork (leaf 140200551768223) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 117111747322053))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311307448517) (leaf 4473285)) (.fork (leaf 4506053) (.fork (leaf 4587973) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462))))) (.fork (.fork (.fork (leaf 114912858284231) (leaf 4407751)) (.fork (leaf 4587975) (.fork (leaf 114912455614661) (leaf 110514274869385)))) (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))))) (.fork (.fork (.fork (.fork (leaf 123709622460617) (leaf 136904835801289)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977))) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4407755) (leaf 4538827))))) (.fork (.fork (.fork (leaf 131406606491847) (leaf 122609439662223)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 123710025113807) (leaf 4407759))) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (leaf 1148880899717676649354309533776)) (.fork (leaf 4587985) (.fork (leaf 134705007206597) (leaf 121510330671253))))) (.fork (.fork (.fork (leaf 121510330671189) (leaf 134704470204565)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 123709890961621) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (leaf 135804653068375) (.fork (leaf 1163737994057491022557568221270) (leaf 123709622509781)))))) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043081)))) (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 122610379350171))) (.fork (leaf 138003542139035) (.fork (leaf 123709890978005) (leaf 123709890928845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 1178595087880760525202285363292) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4587997) (.fork (leaf 140202833862875) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960)))) (.fork (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))))) (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 128108608643271) (.fork (leaf 135805726941411) (leaf 135805190037703)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 136905372803301))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 141303956250857) (leaf 131407411962059))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 140203907735787)))) (.fork (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))))) (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773485231) (.fork (leaf 140203773452495) (leaf 140203773452463)))) (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 140204444672243))))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 141304358969591) (.fork (leaf 136905775554793) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4588025) (.fork (leaf 140204578857083) (leaf 140204578791547))) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 4465183) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204578693311)))) (.fork (.fork (leaf 140204310388959) (.fork (leaf 140204310257855) (leaf 1262776220732490710621275799678))) (.fork (leaf 4432411) (.fork (leaf 141304358969585) (leaf 141304358969569)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358904033) (leaf 141303956250849)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1302559) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875)))) (.fork (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1531963))) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297))))) (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))) (.fork (leaf 2023543) (.fork (leaf 2072701) (leaf 2089087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 96216998600721) (.fork (leaf 98416021889041) (leaf 99515533533201)))) (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 99516070404121) (.fork (leaf 117108256710681) (leaf 137998977949721))))) (.fork (.fork (.fork (leaf 98418035154991) (leaf 138000454344751)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 12885426187)))))) (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 548875)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 9866182672) (leaf 9663963152))))) (.fork (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 1204259) (.fork (leaf 11275493416) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 11274616867)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 12885426211)))))) (.fork (.fork (.fork (.fork (leaf 12886237248) (leaf 548899)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 14228414548)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 105564391079976) (.fork (leaf 109962437656616) (leaf 113260972589096)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 131952670539816) (leaf 98967723868206))) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 109962840309806))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 100067638165556)))) (.fork (.fork (leaf 105565196386356) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 105565330604086)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 131953610063926) (leaf 13087801408))) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336)))))) (.fork (.fork (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 131954818023496) (leaf 116562057658446)) (.fork (leaf 131955220676686) (.fork (leaf 131955623329876) (leaf 131955757547606)))) (.fork (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2433035))) (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2482187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2727947) (leaf 3022859)))) (.fork (.fork (leaf 3121163) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481611))))) (.fork (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3580043) (.fork (leaf 3743883) (leaf 3793035)))) (.fork (.fork (leaf 3940491) (.fork (leaf 4071435) (leaf 4071563))) (.fork (leaf 4136971) (.fork (leaf 4137099) (leaf 19932512272)))))) (.fork (.fork (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 20872036368) (.fork (leaf 21543125008) (leaf 22348431376)))) (.fork (.fork (leaf 24764350480) (leaf 25569656848)) (.fork (leaf 27448705040) (.fork (leaf 28522446864) (leaf 30669930512))))) (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 2236563) (leaf 2433171)))) (.fork (.fork (leaf 2465939) (.fork (leaf 2531475) (leaf 2629779))) (.fork (leaf 2728083) (.fork (leaf 2810003) (leaf 3022995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3350675) (.fork (leaf 3481747) (leaf 3530899)))) (.fork (.fork (leaf 3580051) (leaf 3743891)) (.fork (leaf 3842195) (.fork (leaf 3858579) (leaf 3940499))))) (.fork (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2433059)))) (.fork (.fork (leaf 2433187) (.fork (leaf 2465827) (leaf 2482211))) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795)))))) (.fork (.fork (.fork (.fork (leaf 2727971) (leaf 2728099)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481763))) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3743907))))) (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 4136995) (leaf 4137123)))) (.fork (.fork (leaf 18322096168) (.fork (leaf 19932708904) (leaf 21543321640))) (.fork (leaf 22348628008) (.fork (leaf 22482845736) (leaf 24764547112))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25569853480) (leaf 26912030760)) (.fork (leaf 28925296680) (.fork (leaf 30670127144) (leaf 32280739880)))) (.fork (.fork (leaf 33354481704) (leaf 33891352616)) (.fork (leaf 18322145326) (.fork (leaf 19932758062) (leaf 20201193518))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 22348677166)) (.fork (leaf 23019765806) (.fork (leaf 24764596270) (leaf 25569902638)))) (.fork (.fork (leaf 26912079918) (.fork (leaf 27448950830) (leaf 28522692654))) (.fork (leaf 30670176302) (.fork (leaf 32280789038) (leaf 33354530862)))))) (.fork (.fork (.fork (.fork (leaf 33891401774) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (leaf 22348726324) (leaf 22482944052)) (.fork (leaf 24764645428) (.fork (leaf 25569951796) (leaf 26912129076))))) (.fork (.fork (.fork (leaf 30670225460) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 33891450932) (leaf 18322210870)))) (.fork (.fork (leaf 19932823606) (.fork (leaf 20201259062) (leaf 20335476790))) (.fork (leaf 21543436342) (.fork (leaf 22348742710) (leaf 24764661814))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 27449016374) (.fork (leaf 28522758198) (leaf 30670241846)))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 33891467318) (.fork (leaf 18322292800) (leaf 19932905536))))) (.fork (.fork (.fork (leaf 20201340992) (leaf 20335558720)) (.fork (leaf 20738211904) (.fork (leaf 20872429632) (leaf 21543518272)))) (.fork (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 23019913280))) (.fork (leaf 23959437376) (.fork (leaf 24764743744) (leaf 25570050112)))))) (.fork (.fork (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 28522840128) (.fork (leaf 28925493312) (leaf 29328146496)))) (.fork (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 32280936512))) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 2236483))))) (.fork (.fork (.fork (leaf 2236611) (leaf 2433091)) (.fork (leaf 2433219) (.fork (leaf 2465859) (leaf 2482243)))) (.fork (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2629827))) (.fork (leaf 2728003) (.fork (leaf 2744387) (leaf 3022915)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3121219) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481795)))) (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3743939) (.fork (leaf 3793091) (leaf 3940419))))) (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 18322358344)))) (.fork (.fork (leaf 19127664712) (.fork (leaf 19932971080) (leaf 20201406536))) (.fork (leaf 20335624264) (.fork (leaf 20738277448) (leaf 20872495176)))))) (.fork (.fork (.fork (.fork (leaf 21543583816) (leaf 22348890184)) (.fork (leaf 23019978824) (.fork (leaf 24764809288) (leaf 25570115656)))) (.fork (.fork (leaf 26912292936) (leaf 27449163848)) (.fork (leaf 28522905672) (.fork (leaf 28925558856) (leaf 32281002056))))) (.fork (.fork (.fork (leaf 33354743880) (leaf 33891614792)) (.fork (leaf 34294267976) (.fork (leaf 18322407502) (leaf 19933020238)))) (.fork (.fork (leaf 20201455694) (.fork (leaf 20335673422) (leaf 20738326606))) (.fork (leaf 21543632974) (.fork (leaf 22348939342) (leaf 24764858446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 28522954830) (.fork (leaf 28925608014) (leaf 30670438478)))) (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 33891663950) (.fork (leaf 18322456660) (leaf 19933069396))))) (.fork (.fork (.fork (leaf 21543682132) (leaf 24764907604)) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 28523003988)))) (.fork (.fork (leaf 32281100372) (.fork (leaf 33354842196) (leaf 33891713108))) (.fork (leaf 18322473046) (.fork (leaf 26912407638) (leaf 33354858582)))))) (.fork (.fork (.fork (.fork (leaf 18322686064) (leaf 19127992432)) (.fork (leaf 19933298800) (.fork (leaf 20201734256) (leaf 20335951984)))) (.fork (.fork (leaf 20738605168) (.fork (leaf 20872822896) (leaf 21543911536))) (.fork (leaf 22349217904) (.fork (leaf 22483435632) (leaf 26912620656))))) (.fork (.fork (.fork (leaf 27449491568) (leaf 27717927024)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 29328539760)))) (.fork (.fork (leaf 30670717040) (.fork (leaf 31073370224) (leaf 32281329776))) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34294595696))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,513829190448619188720340996,29856974738307892275596510602104838,20690524044323148489539790337413148,20771693305280312827445610525757472,2535586541190792238241093783585,204715715923834479875035254791665913892,180786690887054981592196098807461842981,2228539930171862519384753442861,2795589178279578608743152335584827031729545696354209435697,43567507215594198805125342282715187,42512821916204311943080085215842356,38944762048520955777485351886524471,180786690887057399296261342489443831865,32886730854116157514563312765433374896712696565821,29856974738307891843248747082846273,25151990491887668129870123727786051,22068687851214777970012097658523722,20771524945437478772865064742686796,204715716399240931661029344854877540430,180781498580256658232740009300354928720,43567269502090665129625028923592786,20771653696034759424101890259423317,18905008394421788279857775110262874,196739373710084838569004015051107209308,4753999269073820604872522731613,139864739934,145237708895,281815159004971260743622292214492958818,3644650234838908665822849798243,319035490701483669729178003869753413732,24989711405599679413259709092335718,147387617383,42269670743487100654289191162679402,29856974738307892383682901658996843,2951377208353343733151826251884,129667010670,139865002095,149533528176,146311647345,159520016827088088620920342422063812722,142013272179,25963385923326578785330459764068469,3644632100508856551023087980662,42918648374063510722972253082226808,159516447083345077272912675471578501241,3288099320137791868688260272250,24177731657999892822884622046400635,3288099321908733349556975439996,1484759985806680735895459857299617038740705919328587902,3268289863133344097525284802687,28337441763843861024897,2341300881777161219535163002824500014649474,162180745131974368052331511499049046151,28336847139157318602891,20202993461656632660168403024515219,206045106109543777467506054760994902166,212692057483891333409445140783845380247,212692057483891333409445134186775613592,212692057483963869696491774885640048793,127617814890256184926303713363908923551,19229546761166655046053559698624673,3624840776063483376198047174818,265862476112590165051119559366939250853,1644360053834124851057981014944967000494247,180786690887016294932716542378822078632,196739374185455023761037313553412001962,24016036828635119678110564402598060,165507141228615969048695701806308954319,212692056859957463318255550433474908431,50021464186260523570746346362868851892203403003619400092127521,1043089252426653173898624286076141053217494652655528160634659888051746461244435534075681575211,20528264767484933079011445046907194,329669314667782341296265542130132849003,25963385847162776283964542435725692,1845472632096488828716892147707692218838664509484638452398272678925972939544727944,15482503044321934251022250383706032213651613364743781179944324995481432012754748969434,165508114913033589042080036710906237408,126832543344393018455382414285656952676590845671896250188852350613363902035941469123252720,1845466296072351777337352446319954989933589340706056013066676616195964081842590200,225277420910215921474229986526852734792697457830862880221983023355306289041919]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 300315861283320358273717231706693335933540862986020189521295947441820955073677850872857265875321701401764647903779449218232698046358773158198236933418045780303807138489735026801820074914826772171390854759570069327030687734437074467223359296632432385132780890275371868233362582522939526933666394662094940401925123115432705136193637172460754360012640494850612736805301069992002693114559934603104948670616069704799672483127681051115863203818182818768094322333260359919613573749873460335218051898692549721872183512651587475359086138818358837459125572961004367276377203758286106395254512244208714429031272042570210840509544863599756446535281210648410386687968149769155409437731386317547808591336697939243344509496939828889376610942145726275087855568872215310242202249656968186748904233721141628636868959070393239736440889525846828870508922260243817584119893278596146424738252460635041438922518170981263516119678723783615038393978910176962137936950869720343712253503173160829987448871676003310007487976627978696508860710260279782654316263346031741940414110284838572843174373916490129323553537052743447318585590498597495104782803830970500983824854521945305261564132552065046375809673102628827028230894198380096771289138042956208456359986560762713818473049702265320508908287855544682237775269981165409109463758598992960741352632147641887282587062403868483229458812784272855573357872684515915257211366073920234182428322898804860360826209164919769444594125658134221078630479883266429239758530478133598514361767246877986395327392520385929888933970881183649870340028499019971296237268944987324466157204293027519724774803361151374896071070624980580697724244758101034431160109271919799251720569049193391900901808861384425280647688639108569324243690987184026462072234421679768221576202106506629542135365576498534077062489873645483771804117145202929470763612142763741956417812999483785940085013212252677846793637530220964035475874431422419553368919969396988292097227569989116102190747602721283750303985038247733030475573038908681724445995703434174807148806369955109818753988423610385113798804041721805589737844744887626802717574811104336610882628872943083352522521249007361186304738962783875735038132551492593078091128844597644330852078195711531639467285654066927652367443287925532599845367080302653966979158976998019068414003565110949083893677931626633049417659182217209242196228090280439231329507801172769724893404637986515580089317158325193929252096028984939278839409791392878547442946748098865323067333324900857931159351307654390009560975635220553421093286945954636028839990729700438592857607361719472406255315486111148330245550608750877467493809140381256901606745887145945836844486021877380334747483169275189070443843826731552650706815848083388406656132333164494221372846888998527393251847303656105708523441759362208111793384252921306833166433051451491805703361735340884033008548187676687353610946831912431068811934492175671045497774841801400098935038307765168971228279046138849997427815396620646398260254578610869825663731247594550278950221714546808105635740666251383147104519685126951792418144628482605497883719503100615727045510798901990)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [209004190203027195483829063202642501465242642108880671530757198450,265862476172014914599720371987679810305,69726994941170833008731430549025833233212940368437377115795232977672497342504826597780639312840332070,26936109646286007343011323707790119,2341300876828104719811334990829858818790184,43162096766047774152942870219264822,1897368297116651181385163511853501401519629233130329644885320747038019528626181079,24989711368122979023220606944547803,1889953984902579864626739548792240260455519209563449851067422484709925094725260275,8544962704982224713423602287412172498413476923895695001404980688956645296831441253004343339521023]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 8120812747515724353555597085436904445627645128853437581578366348749442646303253888779886045489975740095893184100171415514261512362921426869989652074999610484283168208249374352856442847636735879941270300011403689286830074419615825418806104414450689585960039899553093428434770393576941410623176517408336803324348298870791034858246943435063901009226918879563305195447088661541879571594630919225244748386973282174448582609202052988298085987075325608535203884482558226468101924862571530094009296655214848157927501111449029374208350912386918450242652196587076123286389238808562557278953129367575481478768646679715815693041732636544073283797946840923782433030806891343018693298578739151153287957193417614208921826780530521227544038768062434142357678561828800142758553316036128821227855879765665117259179033464746292046935896770742687904076112391608940975213065787586890155268719592719696668848889044693584314318007541501842672622531371206510312166345377755008481280454790535927190912729999584488896832702761901248164406969031084913412680528330178588395792778093467334367254535972965228809665211128376955949379973645568035745050095570219535733283900501490380213784433518494343956187938032294361234103375633362392993866791738429894118513366128315688034314690940278177643083321583222076437528963129270783290085532762707000593630010728552976318278001223042952211690166812623229459379480186888311052924891969591341528999368510339161703333522308731036368043541161680859785460662193226312612746859035472583241692657496675172842617517507110871296591461057237814988641246711419089685968210765658565100535048686471454649213869461261711019068517434078752204243935117272209809664777969426904147577723448244020524512315392344936322951244532427229074413729030198562697996554595189055255834894896813909942384607429256051055141983099395940531505034306817013198349512884879576717031762644722976707203689202125636510255268347681009267351410984104659503150075539724012318944857774730703609499433865445253642862104980668175553562620820998270898427575038453200115589592369143251659303262782436784918307347478883616520032666878840964229252629248533388867494210890080032158573549322614584210492974818254564309185980388414758426752631484791981458974707561983270253330973650323650950348922880382455853639720874818147191933073718302874220339994598329263381207603393035823026013270758295439274564358461185971891126067271221428380796549572466954851172773731800222686675736780884062769029032590890549503827327806890155513234891404860716676483523635218417670412239090640974272797527881383499050751590245033187464872288802716400907134100843672477796836810356858384580733027321796163619974028484714871453237624519860843074385406527952089037913641536885345822987851361277455722999359147865967237842231444438957475839569764468362499827714017)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24990355211806855621439434022065289,220668398865760987745790957904384791736,43242750948432238402841872903017658,33207904783999414310136,29858083935000943687662457752917242,271180037251692689122488069898568996091,271179793743935201531046476141237638396,4199373111202938668743448073469,34401432955729768821830085427598591,60728596319620867661825046391802605597214487465304529838704640989343084699384666451648936213688503766929192883456,7449854708278310341186895514171988134087807051285595018854760112138403296643218475647401337165603369786643713,204715715329584574506237204186199102725,265862476172014914599720371986606068998,38944762048520955705410162441327881,265862475835286759219624245176182510860,204711253397550640790729943694411699469,4575694797429831507103958144272,289791500535351403257753963260164871443,21073691127132568852409719913462501577743092685209110809964599181923829515654799291651640974380768715790262220733398017742101,38944752137747086612768778280244503,38944752137747086360565000124241176,180786691213871151963536491380830639385,40891863459700451058728490971698459,334986145461866095073265998020944336156,289791500822561956476607493682885170461,2341300881777161219535163002771723456517406,149533594911,34887794776707811614253449079100705,244597423605431251003163465779297948963,4536095224758220198756466627876,41657524977320113908159717963498964063937754141992,285803329997958016003047179914728379689,42594189297145527381072347183256875,35374632025900666463176820036080941,24015016763624158979734246875469104,212692057483966287548203083734434747698,4912455596463820795857493038387,38944762012252738377101318684677428,1644360048722908113336188652890461175059765,329669314529129430118844100839923422519,29856974723800339286011030179059000,244588337076025290608459886472533022009,212692057454238801643915383324452230459,329669314529127012267078770800868201788,44542568424457712653901311507502398,196739374274643526250824648695112406337,113278777098418822272698911679437475072252835992901,957920064979232636976704988630423006101575012922627400,23447356888771741744569669006988619,478950532729006328413018994343735838682428207727449422,41945152189828673927506035142104399,220668399459952862018772237913366631761,2733473160643470340087429076306,204715715923870748239973569215937516884,30830530399281991810323858977592663,4912454387537965143628763895130,10073617124970952150459728153669379861736852596975137080687187341527194574251947726149247793770567798112752989,38944762048520955687408959950427487,3941850149484205748954369037665,24502874109260193320881697697502563,24502874146735860711267074377717092,7761770520052960066756020691204876225413915087893509707959697791425176315154755039614669092235561106065692007,2572472061417329712706739331470898129002092843273112248471386012889741638870252672102419286569348185425070450014981035368,1644360053834124834132871930343378427254121,220668398984582678007402633110841857388,200734117808355358642840545602935657838,26936099741556029352577140663915890,265862475865002157194043504385235359094,38944454997077333451023074685097335,380176407275923842260080016913644009504578146004178296,21073691127130013124255331346285803074149092341489753376045936184288190482831101482304712815211894736984221580974315578430844,180786690887057403723516010550748517757,32453915510862602248077773164025215,42837340469862738669863241236419973,5268800961895575607762986800521,5189572799381311270169442850186,43486615319706200879726026239841679,10055269136043031578378777344210448963312944057812995341071196645275231412847996875024528119455823676911490452,10128661091754713866750323612860115745418434137466380337030799488135612944882828388882768713155347698881238421,45110475893359959425771834543510936,45434994447018386152554990564087193,138791064986,138791327131,138791196060,138790016413,138791589278,138791982495,138792113568,138793162145,138793424290,41944676733798531495709248820712867,41944914447302065171209562179835300,5120248157181329974775091893669,139867362726,139863954856,139865789865,42269195287456958222492404841289130,5159862238438462143571863868843,145238496684,145237448109,145236661678,145236923823,145238627760,145238758833,9926833213547587573716635616370046297525872437668367088767981655806431510182284698432766606371519754173257138,9926833213547587573728571374073532094628336418419571598141891670269563731787041725772607080481656638464431539,146312959412,10000225169259269862088181885019713079631362517321752084727584498666813042217116212291007200071043776143005109,140937827767,140938352056,140940383673,140940449210,42593713841115384949275560861865403,142011307452,142012093885,142014191038,142014387647,142014453184,42918232394773811676058716882441665,5239090400952726481165407819202,42918707850803954107855503203833283,143087146436,143085049285,143084787144,143086753225,143086949834,143087015371,143087277516,43242988661935772078342186262140365,144159970766,144158791119,5318318563466990818758951769553,43568240126875587017214257424111058,147384473043,147384997332,147386045909,147385914838,147383817687,147384341976,148457952729,148461098458,148458739163,148459787740,148459656669,10147009080682634438831274422319046643842342676628522076646790184387576106286779240007488387470091820082501086,44867086978116139380684467528078815,149531956704,149531694561,149534316002,150606157283,150605698532,150606616037,150605436390,150606222823,150605043176,10293792992105999015574366959618380208053322835935292068565995870108339170356442267723969574869139864021997033,10293792992105999015586302717321866005155786816686496577939905884571471391961199295063810048979276748313171434,42269848960903835281478738002482667,42594367514562262008261894023058924,43243404621879115461828206064211437,43243424431337890851080237217977838,42837994143311386508185462827783663,132935456713295186360791064649102923248,42838013952770161861408697499457009,41863963074673623860926996015355378,43162037289307330768059620097660403,42513000181990477314493308056507892,8762595218031459531729805416699381,8762595218031459531729811590747638,8762664557181212124314915003831799,42269611266746657269405941041075704,43567685481380364176538565123380729,115651598228505712549790953035593553402,132931562292566370073920231939003258363,120968510211652629891471774231115994620,127614650230198544068040666104337929725,136919246339342239578329906315002254846,151547569558994949788781544544769545727]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 22945660505089646075911943891176593318806838849652366753070875145010923079574587239430277026095848181397733369579735901253584090947105120016044900612484636649725645409954256313728289139381828303729348235591387377856198467867932962508416171411202648777697442975870681214405482157171234305911302777550747488918277111231904207491852695162622763547200488758905631197576856550239352115747223944895165339079172193998886602121619858386513821612257035271129004911267345705011914687080853533177044562052091622447224811303318626910282073727924195600730330228861927256807316836828642974369516939729367677417547380854170123621255800876364293495845926355123824537710289326781702645644070523339235061788576234901487291578430505146328023001222552066554906451063250672756610228875730017103413136879278075966498722897468762900872413950342018646732968491030530885249935496173003474951637080060961514264715069991571512585855939159895833712962620986005346010151064503555310978365068223734739807493899504529719228702196068578563350139737488814013024936247803757878105534003726299298138964200722762302008361701954708603273484940774688703543590557621280894449708024372565946994336531544241233299501263245246031231405530038491252335686982086820123660999066654995469689965869219455792544886086987918988881666145687282573708192905778539302736787988072288639734781427902540004146306020311487210731413275504675491959006880649321970702630201417177064016605196655799266388989406224808846081684466008910837992377912432875822878540639245613934337863357450922658251844612360473212314934447345195462186384043095054765544314144543500934083713424336603645598817127212633182530009238235108102157665792388722035454567337337432601206679003525475454555804203767886876039940304724530240462862603356993509650064352449553495651525223807151954820846118379634360264037747725199609790420834936798946681256446506159913487156302751030225125900227485237349954704534294120802487542511881244861630289190547763956813053536400453390190920683480155781994914268136145112807766943571309388312356763978873560997919501674809706690249393106464182513390393753820501276274489961318033389108153908861051470020330359327634145980511126426591962811767216656362773962028579300526373955878882166464390682970304839186657709673543302157587460657889815911967236903679334694852166671729751660055384531741222971863010393022683840656874355023799654659440422330471906674415372116196573451518475766305031710346340894956067616410862991507963871956846238847486934464481778129764980892121472499205748585557322934166472743568029074281205290035097713421036603097383881157484619326905672909786524115880226884393074745912431675973773919251781840671209308343560518527310059003749504325300414229934470878735369958328740375691159513359909180569186118658853914983297929310441287705550773615575282308924696640170916168771646563826960880757251633701287116812307882758640754329945024809854670857010943379141193460552396139297110105368362145237230082128693365811874418364140495380985794164970454602328538488229870535029369659949715986483724844289016180875521089800102436448113040019355996113779251819949310935246828461208664729683267131768875831012699072131355270007243459343179472876940151807073488583205476976812480427395209940692515153007675416722443860903904028991274454970974212412062803142108782628209147520056105180548938134497216472917408152248918734111592836169754268794942192668331138465328848287201116935653951946173118935039052627461594885221610128617381452952278986812742084534261139765596400331020187182654038687515203822246377513252855100438328638852867201248824884890723235072798756937458803981283765027595659593494316526083764)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [42595338120010274713030112283137536,44542112777886345611356556604085761,45515668438861625791706024665814530,159525209876696388606557190382930499075,34401264526974030852492955592594948,40242836246231619887554211526120965,7413158730422469197000127733374341503566221614417056865076250120769419518967854791461051783897522431949116934,909406092319129680320665956319822770274390509190136110700043959001269933672267880328051921040721993373191,26936753373896771997326899487872520,2931508511770125558515583161865,2931520601028285667213412931082,37159692081219339868212979138926091,32291636424574613711617968346076684,3406956073380423186836915754509,2614616409171798506208734877199,3763492480381300689683561190928,3644650234838872628229737813521,3624840776211147409582807520786,2674044787859293618926168249875,4753961791930654664802058638868,4753999269073784576075503769109,4912455596463784758257938601494,3307908780684068547398021355031,3307908778618033211142551574040,2931567749578026538715247285786,2931509719957967308410813945371,3149471794041146863020470638108,3347527697054273456135469602333,3327718239459457803827758503454,3684254645279851767947855533599,3704068939906147500669728921120,5051104882929962842485103203873,3565412399737351657696087250466,4575694797429831507103957063203,4575714142308998702820923479588,3565412400770423373424914339366,3288099321908733349558586054183,3288099321908679299764377228840,3565412400770423369019350586921,4753999269073820613670763238955,4575714142308998702820921644588,4575714142308998702819847902765,4753999269073820613668615755310,4199373110022220940639400629808,4199373111202938668743985862193,4912455596463820795851050587698,4912437462133768681051288770099,4714380351523042100809141458484,3565412400770423373417397098037,4595523598870706597417238140470,2733473164185245202239662986807,3644650234838908665829292250680,3307908780684086572791647114809,3149471793893482829642153793082,2931567749578026538715785074236,4496476307207549781085215987263,4476666848432160529054062220864,24014927634359034497631122274653762,26936159182022499016046890506032708,4753998063689829875798022035014,29856974740725743464459209144702535,40242836246231324739633639013783112,24015403004544226530929624579446345,24015492193046716318264766279849546,26936278003712760627722096963098187,38944762048520955777487549300512332,40891863459700451058748290502497869,244597423605431251003163463579737822798,2572472061417237930206949627232153695574840373717010910161857444273031301006952019184722957112358106909774125796329363023,181245115454917082018488752111769658049384592709200,58465641185927091345972810622146091599188801689169,265862475865004575045682733644121642579,26936753373896771997313703469291093,3211666669366701461346791100682493295813826135,2341300877963929563555027906856054395672152,354244615838900883189965544579389298266,29856964820279139505146324918507100,7468202697206230913269835616606209096991954769279969724121286419983650187015428984181706717437465018186700381,265862394982955378107340423002442962526,34238985495089327314007140776121953,285803330275256584802972368094839117410,1481023850745019859579198114395175669470820,3288206918668078472369946367589,203386082170886125924148074849304647270,29856974740727514964384231824332394,252563705030931376126233574522846287468,81320617685381837403915198468225725629128807203249520269389671653910715153559939824587253261065940068197782885998,366249468353115024434888710201147541216645870145312877338913204878171443603120200523802346525032202092875267593396276617946437234,149835186243698471462217663718512755161662573675150369557587243314219611981014832531189719772749207156,36997413005813602061590891610773110,30830530399283615249872336041449080,37484250257423127868046414793086585,265863855375867962913309200399693518458,372203474579307724337596985681841821308,3479275619725248328983523385117586881175983742,38944762012251852933385782236812928,2874788520043643710325391624171279861749378,58464347726363382975652953351218050100584639698563,212692057483963869696599885472127686278,212692057483963869696599885471321462407,329669314667782341296265610299314706056,329669314667782341296247582706665690761,82523071487762040016594612533781866187144383645731564908179695619822438555275135892507835757022076007679004874378,38944762048520955687397962955101835,2572472061417329717194704479175380291964949340620076659485525838441659057795252494953751067675648264816138792460812916367,84326752191332343935613733632116077024168907843293154568882895085959175086563155177087956587781578371607530935954,37484091789007808107531414598555285,1677031144686099795064038543006562897467031,212692057483963869696491781488079017624,3763633938869511260075741550234,175397146440018657051985400766827420561547909273243,829430722490879618731146630074117024735892011835123750618359797405,3644650234838800511252675729056,41378641290188386404914592797890210,30830530399283615249887734573471395,314022468434725911711587239776360891412977582215464683947005094223439832120542477536290145596490922423151883525920422,314022468434732630945646891048693619262950786532362335018479737901579789901153890637502354317547385916122103495628455,38944762048524497642419495325669035,334986226650931676194563843172215821997,34401264526975211570229864594413230,41378651200962698327502338215843504,334986226650931676194744017943636219570,38944762048524497642430492320994996,3211666673355196804509224523548354820213675702,5620408538847735341439116704470729969573631672,2945653665003042088581688901435088437089977,200727544564406592507241439458740344507,24015403015424558907461287151802044,4728248030571272513877362856824835262816523966,13756967118583724478993604699322802837728400875206464706242,26286993318060046824709804441835203,204715715834672574343773432228915320516,24015403003335005581424214561461959,34238985495089327314007143192041160,8141586134879372922817173994998779313848241154857617168077,204715715923870747649659740058528388814,1807694921285517272030044870849300280481488,36997412994932088985341109347817170,60668581112232381681842144953609831217031139583101666813417172,3288099320875715681430851163861,43486476661956663344217073532376790,83124298388952141322905800067637630112689072010392840277428053406028886622370486776658281844248050409365276038872,2572472061417329712712207925599288937325776170533672839049331467375703583219327170409669144356854283768025228767335126746,34401264526974473646414915732412123,829430722490882611886499883763293505882429414782748005968207812316,24014927625896553688260121381279457,265862475855098635551324661907001448162,27748455804794756830026510030837476,751327671079381300143742187551609514912241527158019813,34401264547527393225536329593558758,4753999269073712500858944394986,180786690887019922300633359198328100588,5268825141150053860269454464752,212692057454238801643789262742871119603,904041075565377917918433631717740013201130757940319988,40891873363221060705815666282469110,341258444614200906683808091031364788934652587824748280,2931567749430452586125570873082,334986226650931676047007904981048891132,29856826164950110498593756398720768,38944762048520955777469957113124609,24942182689189759611727714383747641438936863532606063795980832314693230344944393242177479278404650781680280035136046700194924780738156292,676029001627746631816143314661358633125311324110786375238552192669193143109387972365785274800998122977151831070840581,212692057483891333261871203593506690823,29856974723799896564157659196331785,329669314608361220295993045049566205707,2931567749430542671314674816782,34401432944848255727565917808498447,3049099504547007381474554782094345973372688,2931567750906282192812317611793,13471261792859106092296916727057369904702592786,24015403015424558925480083706877716,22068687851214777970012093631698709,200727545010072261828227523482348885783,40242836263157024156074383580239645,40242836246231324307301269463537439,334986226591506929154738201590283114272,3049094187148236516265884678856758157973281,334985658654310537019091836544430642978,862311080207371770828475226045567417779263266879826537581291837221,204715715527663444600999124053932513062,10073617124970952150459728153669379862509875155990272264447673879564427274204842240570920261785781923112654634,271182714529760371142857923549102610220,446096283949101959950210863,271182714529760371142984030935738750769,1030085803425866628615685379892,11683460271360928952060639893886775,9927160217373637742910899377953370775169816572433832574076603954466776181826093898190901154162032646333503288,138253991962742876746046859520825104186,45701031872207268902958983787205344575937709013563920023471987059703552431848934676414197506705522281522332798318382910904126,2896611127155318774989106124445039853868866,377178135908714151525500190122170624356100795231704900,289791500535351403848500148974770362182,2814898825899734948486219871193763530479431,289791500574969112473386983034631886665,343615741612568149783125404800753407819,135891462873206771415921970073222772465392447375641241661662637304699319686342188065272443268696741713,135891462873206770444357792455311293812760088968642803105702545892111728712526040171709604684678403924,180786690877151461277913056608269047638,269408099157023010857464874322448136472502234062624600,212692056859965925798992848436161451866,285803329829580036330057194135986018140,303083537579696609788990885333387450205,269415772397458143863466829732639541073837354066745183,121319087369427989526499044688662689905019254314849,10293792992105999015577848343764169558614368633214496407313385325931924097278817846278486385701801057660802915,29856945013239396436858044321011556,371664838849444740957502800406465912741293739902504708320064142078438221373074617817589679551140061415899683703787249559985559398,200727545634048443732645679314963470184,993845963730354090201080174089524756296421469681981290,24015403000916416018380011912566635,25963385847163809301628271050364781,29856945013238510993142506262533998,22068687852419423748623281525495665,24014917728420868575359661779752818,27098388731365660535821866189133683,1644360053833817841928238240636792017688436,904041075565377901303083763644125965554756691874289526,24016086405474498940258565040117624,372203474579310141894088338353777874810,24015403015424706445376282910922619,29856974738307892383735682780534653,30830530399283615249872344632399745,24014927634359181999515119844038531,212692057483891332376283350875260327813,265862475865004573717246933364547753862,34401432907372293315395946845312905,3644650234838872628229469378443,29856974723800044570455812294875020,196739779833647096794409754901029820302,13046170502201543743410023302569245081415803335084165371793,29856974738307892383735677411694482,40242836263157024156127160138373012,4152127990820226573958276153550868164364326363594021326639509989857174,24015016763624011405781651561879448,252563705030939839788697532302248220569,334986226650931677965451300636611843995,1644360053834154618443012178489415758813085,40242836263157024156133766066608030,46408252841301951225325133558822395922845545076640,24989711416483701102559725712349090,34401264547527393225527532158752675,25963385922126507492943202916538278,24015403004542750683297541253535656,24014927634358739277657348667316137,24014927634359919941346655232825258,180789044280397931634582743388680099756,24502874167286566609022247913330606,24014897915335315691232747059419056,334986226591504509679515244874985904050,212692057483949362586764518720271718323,3049095516376232303599166139747339716335541,10293792992105999015574366959618380208826345394950427252326482408145571870309336782145642042884353989021898679,690830155861366285064994495060109288266203215093586780836029109465737570127858015112992901826476804842570876341819321,303082807254493345260005092149665470394,348267877318712142683245419468543039420,29856826167367962137818615895332798,351586159847331051444157930458828609471,2572472061417604937028623621525124281910331153476241611916542169838338322104614704311828844492706207272051842700716120002,909406092319129680320665956327965395575606186367635137265731403417860846508414129240985214106666776238019,281815159004973679185611375051235825604,46360826976799232878591789027057945814493603270470962990858226445434281050166506912965491815187314038669043837791164233258950,281815159004973679185611412434631169992,34401432944848993723449451261204425,206045106079863439670147300489048037322,1742373334908037798454323831012733081786315,4199393661761154389335370635213,10293792992105999015586302717358919473932759125263682928141675622585386594246719414070107090615296625123366863,303083537579696610674488624275496638417,346274602856122751956330644648507906002,180781498580257865239828013289903986643,359053624936848659371366358,212692056859962299464381969707792603097,2703702151933648721566110947290,24015403004542750683273349849847771,285803329829580036329624637465257285596,119487082437334181011549195317255785680624823170436991928047539231590722160360271637843859381871024095,14385576708221059822786843096547551597709393793899604721165727950245715695662251691460558946670563,951961242420507960320043191592982130916340347622094983868871816539177685759962687162005864024684198205413,162184233775764140360870569237741705191,212692057483891332376283350872844179433,24014917728420573355390289171453932,281815159173344404860799690075618580461,196739779833645886687998519554443843568,2931567749135250637747737106417,1677031147119988948711017239522478387402738,281815159004974888111431000675795245043,204715715834672573900997489475398572020,40242836246231324739686423089125366,40242836255903469238423998906767351,22068687851210498055109441380161528,334986226591490000208712833665045633017,303082807254490927555939795688977864698,329669314608361220295884897078341965819,285803330275256584802972368088396666876,334986226591504509679947687204558215165,334986226591506927531406708697816897534,329669314529122173021809283954405447679]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3519236638530372183893224950090593529752918509906997213149545295761844047748445887939878728061332367304022187122160187202049076654187768137024889206460317414317856987327357515169293675488509489273740363095069927852173809706800172008635411540132697857657462276772822817508950994399446364715289462531798579273409470138240858635361437294121941116786545042506219496563851617128316484406423920799162528324712919697893487904286324326218274616736005601600237384880844295629868661809633956474576809387389841708315380487312506285597471273200329274818515149779543384472378001485190513012984650324114217399580254070661197311489426853761771195306808180687746739411773593904686345832618448171450101123865563013148092095083155143993942747982796849747123082283696553621612816344009055152136087524927215880765434098104411159268432284604037074695672727909353058504534024549265104806297860345084095751125378533552858089422329298107456784739109188076842623364866689547834365076000789514033114181434686799119983871034517159523799650084494609973418989815016721315185638381208119838873090788029206762524115904709980666363673233964062098915774086126181508037508868762464920286202570663595020169432179558799858172823005365307143854307998977281644813900942236174282928843910882249788364236160296067016114215051372885753518266630464932655287484682098091029303995750220957757161139352626612761567702792249792268095987412515346140206607574373535295695032373217069827070370977912709329674543195559017111344715428353521662533159843494797173154763091334902389732580707027897372705231088682518361651920702482212582299313590467365297413126014353641191762634195074627456577700988398649174072430744220545730556011490166905461624492406931671980871611169114013660512705951963129215972731501703397923998249336738516153493647930443702263013153269279020932795743548512504484676516804273937951876445644650568819992953862535687328201437288270976600967981761241045573355826285660314325955605589797162900819509642330296234056443006210949933430094091313614897512490347723671154177865136836014377035155396774300954426308812639238645460140175250462193991629304398017735586393914129412666628501658913646790960255902902416667864418521153350941469171039570827487944393786223728240120047683307669151837567042020647839144141288663946753614049825249662256433065805610635870082752585582736541400762345337584123381234299920827930484241307007141204697234113570988754696920919178524438446371017901617416022522030845140435445121270013706195048695297627491699844082611903888681282715160474081375036362066375936529942577168560198478371451773810167767821273838365541490997513074626489817608799824114027483298142074073576655233614948441355678690780185642303312201877655314820121939753995341251397323194775939707102168647328549341135119562192118280887037528459469701206607201372631610219312570415130862372130981745441574200928878345999074625593511651287183944192680416980490071272087567733903556945401559868961621277450689399067574247967370529942105913511100678972738543178113160937918640284637685894622431066353733659848291707782775923044526641463076363595139299500467506345296710343986797240767695018878663528393835937558315426782504240428141390922111214722121264816120947829634209968459729723563516916235939967538224323301050728691586456648106436986294484627479033761976449576748753611619137679373197136425784496443839216187171864266981557857757644956026535174890637630095619086055676257943393828004160324276517737918803496454470670450756518971946901905480247988090826650718802858067380435247367074970345174045943630013543088687149198181065632546204992253706959710681161326733057880891897529849594294154823816233953060918975755774253731290047166263902781496786038861202462493223783587002662061226611363155146635693405707449308977004852931489624243081656976846513789796161043605209340042440821455800207920616723870648076088760864342373850577033134671768439388293483063014687367491727450547748327936748132995698882195244714095589250471674316712833199063842408513500705586732978083180267311171532770947980076230447096779323719211603512124758331970478639054719878867164165439946)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25151990531790484444603100012156928,314022468434721427027215530667987511666850631557252308369367363802860266236200197654385126600629651722384536840017923,4199373111202938668735928637444,40242836246230734389795478748698634,334986226591490001536878406972133349387,24014927624687332720740317417150477,110356576607101798486824804139141376371162039457808,314022468434721427027382412808286456143723655370391026961311858290969052090216384669851779979571884880955525910599698,34401264523347696187571032771794963,27748455833809861944499745350948886,38944762048520955543267370710374423,4199373110760162767775937894426,40242836246231324739686415571916828,2896650335486922270927977336381814061733917,271180036964461581656322212317681588258,329669314667782341886867595063940651043,329669314529129429085700331937922979876,271180767418438420582623331999615293477,3644646608061341673967591004198,334986226650931677817895292068379236391,329669233478722800228498581110063011883,334986226591506928859320080425771866157,5051103672675887553964964517936,40242826342710420034693485685020722,4753998062509238274873430644787,21073691127132568980861321168914432053175946011215516156946990447255756475493721364701420133816943315845416158445756970276916,38944752108732128964166139625084982,265862394982954168886372903193915430968,30830530399281401352353118770599994,4912447133983083493446827644988,38944752137747086360564989118158911,265862475835275876673440246468148992066,372204529363633854591404245344308795459,29208918073457376189238369511020613,354244615838900884223001227105633671238,4753998060147964961446329063496,38944752108732128964152934479206473,2880225728783281935914892614673003478849610,38944752137747086234360845190076492,5620277838513471104152997434859958932336875602,34401264547527393171484336630306900,829430722490882611887124342746459633731324248616651903312349501525,4753999269073820598275452967001,212692056859963508390201584337504180314,212692056859963508242483509958655383644,42269383506330724808859309045880931,180786690887054981149402183444394678372,42269383506330724898931301593290853,2814891514334511264904423498508034680887398,303084186616802718602122595749840820348,621857556063563160726729516008645750255578446718286614884082576930122235836995459048326084844855592726139379363453058,271182714648602611815201425556213864579,303084186587093367470663023254363707525,81320617685381837403886678969303419275664879123624071155654567125933605752598816887584009875428671015615606134918,2177924133907869592566920800272141586536583,22068687892318255800852101250422920,271182714549567408672370972777689913482,54455112777958980425867,16588313339014498345256709231034902215893432865506438653010859178252746305346856479255156842666124,1426203646406363384273394833550,21905774902143333542426947486849167,36835133924361464179372770690439313,3288105366537777359709937375380,25963385919706884966298264565880981,3644649025912980896623501023382,3644649027684030461684249827483,3644646608061449760358647896224,24016086405474351366305971874011297,25963385923326578659207678086092962,2931508511770089520916028692643,3644646608061449813135206029476,3644632100508784434046025898149,3644650234838854558846250686630,29856974723800044120025480812861608,32453915507237153225034192329906345,5199430377267353556949168986282,5229169955971864506967905409195,5556111869978225804651614345388,5229172374118651645804191094957,5278660957928441062175480715438,5199490834480320189646515673263,5159816296010221388152397011121,5278658539781617894542712936626,4753998063689829893392087128244,40891863459698680045194426265114805,5051103673118555368540612794551,4753998063689829904389082454200,24015403015424558907461287150885049,22068687852418981315028874801879226,24502874092334789106400322591856827,1666138785144305195157209197622216601213116,24502874146737336648951355551455421,40891873363220764783220973956241598,2931508511032147689380639905983,4912447133983047440458673821889,4575714142308980675212971579587,265862475855098636879760462186579237060,265863855375866753692341680591165987013,15578039514540277747539672810264774,19473292221276414624823875779172551,16226838893841764404973337294805192,19472222525010833725941464854567113,2572472061417329717194705146728374480235298075751530412412969423509467174493064144548760718479386842998453075352662153418,314022468434732631493494199118088414553917821895808802593754465039762976796919820517847157710221152601719978932148427,265862475855098635551324661907005348044,10147103151055498116387640756354933022056986649789360259210012452613668939460346380783416070057416348080904397,22124647882680307863585052748018757086106523854,41657524977319446616675792362226858838780171884752,84326752191332344469708270339207652955065992828247087186952249793154730029746468468836258343465166667863392622801,16414992826172372935346372078371774988754131154,13471261792859105785240637401434445707944925395,44708187054823611381212000756976018214922591563060259942646604457248266572077190050039849692006229511382782090748261770041557,45367538330292227469483874522832702217827675548266481548743583680033869498118031746628564395801992745990105095609071905642711,110356576607101796620902541725073395621210079107288,5659072544369824263661101754268883350096634216436252667767959362848645674143737144661954248371012493064464593277272824026,32887310717063413337113088666322112093838343510235,181245383025747839290583665398798318501103398197468,5659072544369824247978240651234088980783800214137556239336790332952674686743945514425400258937219055863436128307256596701,1676260544721728074391595157167801099542558120644516062,7405832655301804404521746210157450099587636540951109179617,6794604315927633450776279633827625209982678424247710827861520495024354,14585825492838645143011376381500947108453397342870540918348263100979048794954186743025211642321123,14185327923603474502562309811594156086965390244928668523983192799512382596370316639895906251020516,43829788191502278695141,27422946905149825990960749471701223,26773830569670458164952863059581161,8762595218031459423623622881810666,8762981469831269181649889574099179,42512980422099431470921939364714732,43162017529416284924488251405867245,41945072953197184699051416328706286,42269591506855611425834572349282543,42918628614172464879400884390435056,43567665721489318332967196431587569,43567606300366547082898871844706546,4679299420635788317197371000397850096766593933841573895259993997848536223985928946191166576721112002566658291,25963385923326578695254068902140148,4728297049178066305686955455784187424462182645,9119521700719082401636589308024369551642619197301331587578175784349944435658073202326401379771068521346341110,993845969037969559076463646693601009167681156938832119,46408252841297298927339886353267232598134563641592,105262583033126436868710354741890553928132723007791325388052729,371650874001753926377699706789784703411445519527283640446365070032044649545727188659754490399364947652228316808996000600869148922,13046170502201543743410023302569245081415803335084165142779,3288206919405948228712668895484,1666118846724368421419410788357719806023933,2221506863867554576318773573476815794346238,26936991156309077120605513596705023,37484250253795317373506799905511681,3000341367758575846324992571310769208843100172936078967808880689312921507471568258171122826493797311364573803034627880803897073309954,46361149758033993742165496017688756928182295105500207455199349289370471927679760823646199023985188091154311648855758943131907,38944762041267400859782169448192260,41732154157242035508620232254676812666522739737237833083263616543598281695560372300109589631230159515428299242843712704846087,44542112798440445962242664922519816,336450965775610768980708120467655711082662626968801594081896090981273089973976082117254815321870988164663779951087556817884125449,5094205383538313009673869435393224502587011074254860024336252628605379006827553133336719327340982342437860774408234309898,135573313803,24989711405600417246976269611571470,3644649025912530536666133600528,40242836246231619833440647257561362,816266684855356385241254212421818348504532239807242814519958346007,34401264581377316174745946485430555,46362007353781273774376744081359223467065379685785633131723526871700866299236869669314803215172156370592668992480890071390492,40242836246231324613532849448196382,212692057483891333409246967007078291743,271180036964461581656322210144965105953,334986226591506929154738194985697155362,303084186547469613035870263197219166500,36997254528934768365829408539547941,180786690887057399443330880924664699174,38944762048520955777485337659218216,2703710616775713404783830341930,45515836837394956248528956885735723,107070094150657060350528996536728050064334949978764607647717677,37159692092101738279995128829876526,4714380351523042100796253968687,4595523598870706588606110538032,36672854840491326939714692990802225,38332820853853299275467148242610184837356228125455895430396190242040449121811334198411259159823737251068716882226,36673023200336669751432079271696691,40242766921589124758391021220960564,2177945402042579981707936028535229224818998,2482843722555667435134981601133584575633719,329669314667792014030970073047151057208,11182440457154461119136981285411326733108397118503178574141,303082807343622610384487175481714809150,34401264526974473574346326309706048,1481004571746467187767210688394810408147265,36997254528934768401858196700043586,40242826342711010330506043954993475,3288119873500074831258585700677,350923493198474048044319940170211465543,36997412991305459100454209546623305,9809162813379557668365207738423880430771185112591521814858,24015403004543193477223899436587340,37484250257423127850018807111457102,329669233399483760924227053562556225871,528259996122553125859839694090074859684572028957901408817184348507,2341268975356205881830385299460412090521954,303082807224774321836418643356385810787,81320617685381837403907050324320387684783512564612785458704267866321581497079288179548120242601767746027972041060,29856974723799896546138862640339301,29856974723800044570458016686971238,38944762048520955777467745472911719,359576863403677153798818078271645522280,4115960694487448173566957752188672382003262247002013874897783501086178880423193194736597533525148736180178424886949157225,1595404420867097256681728889255074673556724579534215533,271180036964486970131641859677476362606,334986226650931673685770582966497188210,334986145461866095072833575474259827060,334986226591489999765774803113902610805,40242836263157024138059985339193718,212692057454238801643807279340403562871,34238985495091836323404952289515896,38944752137747086342447234636355961,334986145461851585602031137876040489338,334986145461851585159093107324897466747,40891863459698679882996652778887548,33103031856013376667005101714086269,1644360053834124854685791491456983064058240,43243523518530599723453031593023873,24015403003334267657609265698478466,33103358707245695955364507380619655,366247485185208653688963380458434480361381430087118132740390986240671628005971962638127926831910571942303646234174191376107936138,319035490404373224449834328975607699851,40242766921588976751985115715246477,265863855375867962913309200400767261070,12177148849113675749581782675576498405100329361,315971628572131556474181719606844038374655247240072655257643096473,138253991913213185178547718289151760795,301056916409315745814026653,147921341859513336028391724269784836466978550423118808675714694033610903106715378598369145742854035874,1113222863857309863481636037466698912532708196073283281565705302845444545521256510642903780665901765990820,446097317110909466358946215,36997254528934768365829399681145256,334986226650931677817625082695322966442,2357306247030429951114795391405,2357312293725581489278889859504,40288013329350044785073,13069553010992042246355860416995210182237063697913593567669,18824324472458768444223765541558714,46359122283477600367916233536352020469203632805537956023296023068293870193441680710025806018851720934037573885224223059843518,44715231907040337172927,10073617124970952150463209537815169212297898394254341419434576797350779501174323304703764604603228991751559617,20690524044321821152675001957358018,38944762012251705233330202360158659,29856964834787577560138378168932805,5051103673118429267748898937287,38944762048520955687397951949019592,276204969003942672666626380391608870988368447105428548819190820462441346194603681035833179449250210303282989292350897396513872333,2297891166231496493352251136462,45600675622578395650514,281815159173344405156019659441247263187,5239117005438424352916322687444,34401264547526212615892416237640150,303081509101040876746742897576557943255,16714508108865358656111707921324505,5457542365090772873681190915774975492726186077830761655253376083893961345909882043988621444915324033662222393486392531419,341258444614200906684619427034428554374291904668998108,7449854708278310341191371848332611468424186824033304548292517535426794558981278692471721420546729479675943389,45369243023613859980163916065008789254750996253435234873119489759631215403868796747655652469587839052339300537769897459030495,108163253709872121097180694791625973284947055876577,2572472061417329717194705146728374480235298075751530412412969423828238219614582041844002824712800764981647834166243465698,107677697782156332955455546982673157297491663838976164132887012,204716690024226550321908722216968264165,204715715834702797636837746145348458982,3479275619725654016804185228305548730739825127,225985960282158452068882472643519617513,2341312181026748590427299748861601165777387,27098418441924980053435779555727852,37484121499568750956658012177537517,47488005385650867809735789113038064164942975392529023827896601538487130607,117294695086869232311560892440361669062061644159478,29938094473203659080596152629402104,117293223019910732184381796217666808562199839218170,47371563053654512605691,20690524044321821152705788283394556,2941594590952405942802891414015]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 358910799812323720876909328893721550219775816692325419216357818542437048631732294642939321249418614967309587813942056250984985495540186287401227602927371500023183423706253828334287751142761068949487935724110335428005870092263616404876234245361317278032012315955050642248769269679167990958966677880882038997215954069573054711223497275652138946697933029151567217313203660832089252161680400177254508431056498882263016711910101675042932523324042697003607503845408496915432960840432372461453145230095746431901567630982631538123195647362133167382655938550325515295715159022173881883455108940847133331835189087665111976092184853859262738626688068608969702105560755625150180623841248141424258937049464818955550191623811131673215143429297943811563990852762971375380282063478899618573401004073139098061118642341576870469622440472530266483196785517266971090438491956215843461290359469346309318960806421315176074971338352143417674359347797715855787377198359426553391056188749419717193647089063590718479645920936232054001884373057197186191940421946323502760687191480950661673139196499691264914519737925676524864765050145958373586145594264041419552675739837659974999476766009604930853585036286391385459332560336748987384838498033622344440692311782463280502356308745999991542998782533151159857628549727510025630014089004707707862480938938751208949364507424801461805250642340927517346078916408183274439834949197317170248798175838495115073062592018550305281422393511256475606490612570638112875548024700813205636584670781774200739891780226004392738377512913747184751604965846987835542932833535577064973275992561609048532252241536418796233366530711210062008544132438957685140273285133013234752874801175550117643389384076852311108973389393012389226731170518946626470187538836777160111740449532708384595801511269421942607973048590799938118724553338899129680173583036587152641177799784504387008447713778155885853096479636260394121094677412951085934015966127068401120756602241484825743619688055594395451952045952809496184575717249523099018232461989432117429509105048530220232517049831095874076114972002367674857209918629550515153321591408147946760635270333530459480366583541120212725882482127567036957877962036711755312693860797685753247851148466146145632866283675407370979198190355167482788274952166480733514903300803608945414043706289177311203998872235838380142138926454053633894912497310327492010774534716748486015757175209939763500406800284866485493690879738959467650935791519625741608597659950421744951650745170205829482213497422870311310683420169537369375173416636520875774138969203244415532148668615398724415538187546283068922706054335818683818231203649180333418290395542467003627410965974521484121473946826145672351660393921147555411252987671057651827099632320459600334371105312170655240071106104151886907205805224823427526396690417389970670550141225815925578809742859907710859964640278187439960491785909312426032373994447877373792971862892385892882628621881890558843408072038505302797797590932367737125651558640919997673536003807135564054498495828795243943241295537611341063988537817658610201469265924992589616142986743934645006336582216179075093648865229923667057293599652607657876623301037163222172692938797251613383595297894286274981658727991120907838883639590050389286610777998021813239084549926956329852389705009828248083068503815915275175859653208776796927213817359002080443354290975600887543763279727162851680193846765031935296364839987975971101922546499594182944113096040125424190333441776339659984709311553084753353882951367452542203219067539116785404651792365180563316387459736381030608279596652350868983193397434552151235981908487661041308440306102263001515313419578536780480579482892931984308875256183206740557996129321003257055983983863984350442233911566592542986617358054962170769143907210085228676535365017020861108885028995911051597774555274193339851921969251410607603752674923883209098626179154356408015456069117402634089613090758891260206932236000188624307370837098436186675665322508927247162364505794378415990130519368117464594816167618565213380441833145856733491107515570112040140725152251067005343944561933198327639851278)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3773350051625434138254670109185,191421813670335937805569976023244347908,350926332983410195683655685715863607814,2941454345225658593522458630664,12163321420428735275814719365679841826739547524187421055505,5051680052104832021137507619335044160780362269435690588701,285803330275239659693887766500092615198,34401264523347548613618443095382567,285800165773683075890510620397005117993,114098477610,3307948677597569298569443351083,904041075565377921905630841241999991822377204750490159,18418567331989838239479334831397426,1121691655237300150834832274096994375998006,16714607142861346644334175993764408,136926061724209164176963477847140768314,2167055037397761481102588292872912767130171,33103031852386599208192030580415037,172635677713451532995481720836338581841351574941258047863537837156893705515343747104512607060740122325272749049287487216412629566,1359049652062766797311001143235856405186394877626620479,3773490297352181487535102892609,6471012543075191926500488300296084521006321201795088732804425400654404,122688936517,329669314667782341296679943664056048199,388071239078751689385286218,36750111991715876575819,4199393665450719392253900003917,11463938866548280968041886031634095326540864080,47375869029320257706577,281815158925743098524559968990955739733,13631047040878708231298012071336536,16714369459580958693520917608536665,2009110840776696811857920514226550019824222,2177945404152109054947954840167721465911903,2218308390974365336730546080635478905904438497696918587581600566000549193113686312139521064118896767849654167986529079099105663359588,26123742508572972948070,314022468434721427027215530667987511666850631557252308369367559989227895249257270111134920676831683539290324973230697,330042799611146500409760362,180786690877116401986188172019386980972,35421207493800379325038,5796875657428084449430638319462654316847371365659859237245461354257007,29694695638721719507238168057715312,2703769857682865580741826779762,3000337306230703599036698770371173800858721668773522749319631450722748477067347764261909872067133932889577337792557495287300959083130,25111423198109535113332885581654124277511383157483258131880577,138253748573827632040485981406441773702,2416733410593332912086616513159,2248356640289046589891889732232,446118420186129790085995145,18824324472457735318339504377698954,4912455596463820780448492329611,25963385919706884966285067473132172,1486468365370321746775119793369729260952206,3644649027684030463883810871951,14318020388176185384215104365935133688061860496,75910346199165424893399599122149139435495305404257767401138682439580237996132501440836591236551759050043964889747,36997581370494353021875997641022100,40242826342711010330433475649772181,4753999269073694484289868012182,212692056859963508242483509961071532695,4575698425240308019120022461080,34401264547526065005911029542263449,314022468434725911711820883728774504298100399846867191822400007283235084135698966514492562226300719485311687866817178,5665069926916174185466294130525975122100198043,27585592439823330492333388519479964,45367538330292227469488360574302863909461025781091534194369049875382261506587213691288022203192148006766187067186688022387357,690804753951394561520781329496348752537084987077338408122166788684523908870499161033616938168364932351378607411665566,13203522181380874157370691610346478247218813599,12848960464113831284714535611809212740503681601742701697697,1592550110132024382740481360176909799977499658362657445,3016268536164266604342101360234427708220789828257075796646,904041079178468957027499746278451503659484231619582631,16054316580034270824657953804492514187242756701990739697686854206356824856428377121165998077090474,13651331164623246981963554385051768058314714114339505331496432397556827664925156502390165729286827,2060145019191591904061881326252,2060145019929749903983484869293,135891462873206770444461542167267956105198839352367522913105373068667007940336992194953452917778127534,14318200083846341834907335207573727594965736111,4415972265571236923769334239126186433024465584,5538029581334500423521528390389310568272041449015417454847411086091789705127840608765874865540663693940288158183098260145,44706482361501978980624378834494453217581790722131867785010503964087322243764250345400388582472184750486567264229816772172466,528259996122553125861043972448402215669221564191593622248404130483,24578763327041956166453053532152582210765962979924489775910560962516194364059389120589465056366770684606901736954038806625672130384206516,26936109663212002033449241367943861,204715715834671364975213941032007899830,350926333013140101358080030046031256247,329669233399483760923632574006180616893,18824175867664487706209633519147711,2874788522477691342063081152862347763980992,26936109643867417779956117622102722,8762912169371864912962428359252676,287035709996602106764203490395947488576733599671470192875501516076610519888933747241737121949389612331193826750146453106543663813,1263277701442455108068966326880870704356038,301753417108369114557421735297004182215,3044757559648160140028006208748731292536388742076021110259631978025618524382720928505309971444418406553936927610416606392113726331593,19473014850163799940082901797345995,281815159470502001936583259827099409100,11182081278511535355100541697078428808426179378748601178833,3288235946022209299714379651794,2297891165050778758643886168787,2572472061417366413172561054630304264449873755143589974786718783894452479232581443579266322065772750057884427936457661155,1365000156068302655651921593861089303577061278221736676,4179560028158991884237173529317,993845963730354090201972629828691740098415605212879590,8032388858218151860399957738625769,43243335325048703648575686997056234,666178500078648012013273831941931328500775922657718988609462905373488391407207067818728884063246908575067747249134315,36541956938209240966662420811063165305217582471917,121319088017330268441941222807873188454673724578542,1069699889406013868998261840625,1677031144117637729024191920768487007296242,180781498580257865092398186884493482739,1486409877147907927196495103754901710281461,22068044119972070678404813124016887,909406092319129680321212494990070153715171974193622792511179212025586341725880685944060826453629095484152,3773282345876217279078954277625,2482854357028740152466532808236059095997178,81320617685381837403898902180415049740437886615183230109187230608767910703348124266944442982665354777154988120827,36997254528934767284824751355370237,36672904358092898354925688955771646,22392612181561399754918322407316223,11182308758318382635477956211603936689588514925269689834240,364888988044835015278616128166884973313,1113222863857309863480179035793910118914130648830950194562237859664141756686965492292941057324797283900162,44542310872472918786137769783335683,196734181541972067974628985725641661188,212692057483963869696599885471322249989,24015393153007870083274670648597255,26309973458911816350915357375796114938979361594121,33103031856013376667005104130005770,285804709479109633116561196507926567691,290172598959535249886321420,41657524960963959850114272443703956408225908235021,204710522983212065327464236343005190926,285804709201811064316636008327815830287,40891863459698680045194425459809041,110356576607101796621070923332704526101786609883925,4327491093761651198477917334274031770920376231554446104516365696211813,177735384003760520365056612203318711447033788479850412985051880298,13634588975388199043094391367419139333993302822670820973434,3288099321908715335158465960828,51227256344422782453785743088506811751958406480585741222550429,26936109663210968817620531005496222,180786691213871151520742576019911252895,29694695637511465467954251117861793,180786690877151461277913056608268852130,212692057454238801643879352328409586595,334986226650931676194563805780498979748,172635677713470005091160899049236738879828664827738581499093432115271650380583530230697685922963030377213362901377152614842604455,546329209269126762632302446688593689638892361587204096438724303787,45369000937687789332467952688310670315313386678907759945935785692291547286479324392472811860485856937530563461653887117794224,38332820853851932243764156372934119237706220653245335432453670799176321431847286854611348754984560203619805273059,121319087369427323371008308165183199401885728611301,46359122283477600239460144862331451272456024856520238857021174451769744863430493556620104326735621764070660687523545738222567,1481058415947535167675331137665250783140842,3307908780684068553995091123179,204715715527662235232439632857025092588,354246563187936337726579457820912327661,2177945404801116462586411520497713007827952,159525210124318249928573527304909102065,271179793743935201531046476143653559282,1227449845708377885680339098739044084466526457231155832161738806195027805768416630925775870246989737335795,30830530399282434243902862874024949,4753999269073784576075235335158,2613538739339776390724860315835911124065271,3387302585072822131430645242874,14987908427791193491983169240438849715256564732,106868932620058592285278143606612802948402671092047824969374717,27423036036831769076487460338375679]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1763649126782039944120108952945512760375298838097042894972395419908568347470355489386495459964654965964115384615161073430337713914686671681868467953650642378729682586000304506020882968539219412852481645446057288050854198295701907406375581238371922937888232275647245890325310025435892793997405901184944142658201845314272769397857415092351089314507466387278844928466394806029470678028817742492484434972846600584053234306204548018084286525337515772015670647853776356496970380434591396889947918860027565391586707442203540924985286095737095689692709702057440084701619559227299193050381824119674168047574758172199601258927834679156904243176989359161502346297665549413095631887584517946964060881509099456780796977241533910542630524217765316299163060642577629553589722433783164134470448248531366737794883030845689697908165576180585114666594652627193875575034939677661118437881339159462332053678804358539269743533018514522909581146725038556371826355397989497745189596358742932104181948940539591732626451179398825185657786654253630308881638286020893465220576125631290656419303619652524106831911392263135858166519363960078237581464781815948281383003035566189874097032651667551373960889652969455781415479603588534507512201638116531180375839132518795884773700686492464074189870926586772271008217231537709847532770274161298082336115268694496672730047046688501485679288635636278333000295161775720989704668839200747755582816857134326229489749663932292724995910198365337015304718233703340056250700155030597709519270412710563184019633103825698136652969605041773940015678032586346505127150337670687228496658128943502755382542802542635755461848652297158440729556282221134363989642185014502124486034221871541297672385275976671264851651163636876360037310739965180428050842401323537004473703465467996100937045601308359339951165674967052877686311639903997226430370353228654393987841781771907444878958863339402217655623742410312704494405135100919820734497028074457830352124030821424052481092066090709594838577614538244793460630687539044385283432316119480608246061276993469309556273767159095299920491443594434713827022286356001558145430229407054922156046303398800785711478154511410103683524782126631450592361991883666202755116232951440035187908621316435436665115362008701042453324930494242468043443786618136806072183198600037375852648697911975907955142874233807390813993658216431591151594716237221160235173478606176111875173107586734492952091710425604571445928721627402989586355647198461560083309678129545753915151217003461015102670720165614689257147355971165834158235449697496955891679451657566334754048565131866421373815013077260903571218139523685355882780673674393037972303468221854371861254009039088710718455380818877559057115380098825105281253245464941939910330823755223265720316183071264115516861500963316969751510108975727177380259184275916701984756614892037749734633161460161392299059620738342103930764607560910809922596104332298261202680110123537237147030499673110308925249758405730004622911321073958196539229899088213388759385051140256439232487780060379763459707447467485378093896023854057738192972576449669687437457577278070397418511769645587055629850990989458843208097455229795547697336107853555165717781449865095517736752646132429469719778537242259159991348543662293401052710432469842803553306612541212391048025548095603241506732426977072962344677246615005748585732620991802832180619806561153563252658737922898425008609643155629755465962145515097565586720820334648346849344854566133941974710089037992983819395016067332431876789691920460180281724609948223774279733451173446004875304459106116843476047545915026)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [24942182574789727328577141667411524332470887036318204882339635370167318913906980446351387519009627643833537541962626071701283959925218308,4575714142751846661379248823301,22068687851214777970012095779478538,3763492480381030438511077399565,40891873363221060489675868712213519,2221528798401520984850725632367132471467027,447606166437974528901801482594923707482724822594568421091072646167,26936753373896624423361109497650201,314022468434755028940915969007076304795289359591561037389426102367554716516735243405155647794649305480690036560206878,1484780446829603364548063131018593270908791478887554080,334986145461851586930232706987282144289,25151990491888110851714699422800931,61846441990025262051576792303910200922375582437207864677431658577259142182,180786691213871154472293705198686739495,334986226650931673685770576361911229480,196734181541973276900448600354816367658,334986226591490001536878400371842358315,38944762048520955651369154930252844,1287211732447286754534100815122849225521768033678695470,53011559360856856585287904925659868458708321626127177141537484621258038325,957920064979232636976705127283334183523009689149217847,4912455596463658589289255050298,329669314667782341148691644515498761275,175401428183101427229613827673078337083423846734910,1742373338559495515383820211353284813102145,24015016766041863045010915011599426,112543654968936352920353586962009383450412436823108,329668746621653273283506352882944744517,169715753279169237361576680487333813542428279110165264449897228173276358519099225841507439323449541858820757024013127231607063798855925603399,6794577987854716311479605154320693656927712817333442678467390161558601,10293792992105999015574366959618380208053322835935292240217470895377952726825881649314250826018717517893180491,112498021908509621475820009055347863115289884623480265897679950,289791906777793382988576456890967006287,909406092319129680320665956319822770274385572274680572214619390735250859581421172372447478160725079333968,289791501060241607873256039778228804690,289791906708468739755433353964437281877,40891804034950016671849786357062743,289791500535351403258168309819045747801,206045106079863439670147307086117805146,13470597561009151205735280425850159129778658395,371664838849444740957502800406465912741292744831050832871992194152403387335290051172494294569185414790722139552361784881409268831,121319354978374359577964099074269142554329829448801,3288206918668078470170923113570,2482843722555667435136162192754301986937955,300425406057157998603785636589214997604,103124192710465467297173008672861775347692956218748890329623896667728632107014693273395075400858166405615227822394385102744664069701409170441120862280811,329669233399483760924100952772989852780,1484780446829679599098476485068340066614505056675208301,58862568374311256329405420677104155423026272332320249501718621103188974703,271180036964486970131713954655714942064,34401432941222658986463332766325873,334986226650931676047007867593627016307,22124647882680956930410182475853566505924336757,285804709479109633116561196501484117110,25152634298092483190835011294272631,22534351850377357631708021832388043969799784354581482275623975488359275659789214372201786339251434346122236671664185951985867530682080378,33207904660844987030652,3307912409379988781548408609917,26936258217225494326579274665303167,343615579333458902830439810956124036224,22581427135289880747138,109644454175810627351872935295226462568360968691861716530959427073802135695180143495351834642640641156,200727544703063131495139386151300013190,27098388727738292781167619959364743,2814902813746090523622507485805807757532299,82973991663654615996418655512823475942757827671007122679183724391967265630281453120992657399951981315549946813585,41945241321511058780127383565475070,252563705030939839641123597313348869375,11107034378591728606936492443453446292455038289,46362087840997517501910899095471747350937465204080999087374895266944403343240571851424204244560584996420858234142191249366403,1210126202607623820528841113190313947480466454007975944778266669998789371058684553245107527045,29856826164950110480574959574228358,271180036964461582246708094695778295175,1655299685651887890159782656728240904864029639753342348,4035079456979229408447809304809643329202942748077024013821435627748964644902012567874666948109974203881208955811429195152,5659072544369824247978240884865824152196016169817454891062435484035075651520764863809127101485652944373048848614470819217,368966821544823440082175602931364797553652427772615515889501818500404395430584364053707329682845672615202927296079713399231061395,180786690887019920381739585985157635476,43243572981725786817421268131945878,506646052782286946726394455970137815450218886815367313096240064156017702116760,689579754231973120327103480778578327390843512279744831814165622265806961302448460314725059983785653045497883739135392,3268310416200443119517873315234,336450965775610770033057063502560068817521830640219801755802250568413259539571554445910563623016286881180105118201228866667781541,75909575574670926180952371880314669048951546572959668770337318951183292883735711807462361133254155636196937670054,1287211000938215508474949881725170113487281145943367079,121319355060043456867103957465123348651404796468648,20716550780858781858140007661765058504948310846859695751783427851898646997820151324660460835289440893348886826860237144709693888337649080,82973991663654615996430886184451422753953253634232041877246750304266290702152876961506198832221590238280477154745,80356661767205336419247791762621884832238187176470805066390971,204715715834672573900997509266607873468,204715715834702797636837746147764379069,1077398431182277456750464885939911025171501514542665291595485966029946362917415424624950844782104660778438,40242766921589124326005875112582600,1110994602314944519908948062944137623285534720070255335061184399846615160870575490401782624271766976044524,5003474876996216532570738344449501534821682579073043341923755642007775304730455578516585116985973538430135254925906648575]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1877688297982843183730468470259854787979518369487105975846525252998677705673673034259401396530006035786637341382910548932613188052471433331998569951257176876621506630998778610753104343211243274836459058799361125537124232938182254317088445422404082939751511358870377561422876775528547586325445256975443000676006307608456679346354955806911302244979992572341010286787210143081398480018287669965603339534663168443525320457366043364768068554519651832358330720548120117721754438209717539445112334023898690116534912175098056843042887468885737488278515770866459748551988838621821630885764401914766519583797610284127767855287991288315853267230249701536652204236856777313700683719931080098636112426790475405666709481345615576771344689508726975578740495045887494276488426349858096281151711168681784414436434365009399819240148583341577214392080621564743727431263942492070601366184588983696288319790122743092948177474678870574181856225045257244473110343227783949359153479389829168230621768956344630627658608025014137189963619056020459458896968523883353595306264855257325570879943356972905377242599339420037485741799149505572147034752001794524700665129413838993794153208014596412664899287512904303883227017111793354480693481455293196519475497423524064462873864985176664158667060718017944366168041610637698996258370097010043572997280633489320862384941362320908599430145984863845544006042332521465640699229211571756189342948337553256270215970227843303871766709148972171618765215927517072135709520589172312924754433824469694068498380549878232044317729487509561122908581307709127108659057693399880330075219087903440819094411531069597423121878140109283591463482076262470621325490406680306955874583097072281091623190094240424608149630154682985027679061321800909609785986902721932249231515546366982563398276971252213021011120990189124580927109090681985977479340167533494500915805032928519600848361968088058519484373189011445022697999428876515904181057424400768418136638939130502638452048636733817749762689479999226445132982777369899926103094674999078931495529188848401302199891673149886502395155041364445745070681817115391077992159319395793298771854492784138388945037317773554031182864976113958869079970578086446899972200040848985236261090445968724835328054768990648111151434507848324811739648887860717492885095407101274305480444119572050774217002438061230667149144060187616557026604344858118826635469762696662706090126626541915638546319538933626450558399044915729683608455861972746178590662703993306795989449020634444865981745415275513975339064142158603264582607764054736214661873133564008098709518176157630340948635255841715785556910234200775619253207176637350506716983588526777469665227476619697847879171166658466755813414334060975573376913922147193751276305519125396380713802846941128883197527465441082588044179491652419919873793571752705131280798477903468171443964442094249887054910665151259310038913068354174182296836176222239002785251089401951270598041729416304527534730394241126126120557424346529917349420171440476271302706441130178089038926482613426782164664624069689583700269248260663937898526404070741851037769952124394929525198792367951089621466140071290891587800008820001606)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [401546504414265233750728806486720291108759901489477426010223287951,909406092319129691262445179507383789894642463769745109657114603478188051545131302596746830805151355346576,303083537579707492335030861186820480743,303084186705946492017031807291598577384,334986226591504509679785460852628135658,2482865657495113662605295542835860522409708,23060778196970033075746697498885474254476910381,84776730046938696971980846140639459486599932550962,336450965775610770033057063506661631210324711978872067829309374644444784814051163420573817007577991127284905146485071468344483636,353595011656118440685056017081438379830,379785911426032944995498605969132881981850169918599114338458214933244628041384831437053572468125893975181690179670182931202154298,3288098111949878052395382513469,690804753951394561520781329496348752537084987077338408122166788690510219577006539386579231243170827599889307107696446,329668746621660526839036609379668762431,38332820853848377894452339757811661697702505844914893502019016868546592244815120307223867361824558454421009309505,3367464108536527704703445376836,348267877170094058631378020885573541702,289791906470745565996116862691509182281,38332820853848377894452339757811661697702505844914893502018989928320554654926944155053733401594627181900625715018,38332820853848377894452339757811661697702505844914893502018974954505306286591507305797445187764071982603601813323,4679299420635788317193889130592243859582825420521837585695677481484442706900261707962060601612751874629410636,38332820853848377894452339757811661697702505844914893502018974954505306286596159766081586930567189711576889401165,4679299420635788317193889130592243859582825420521837585695675653626136020648231526776219067132808161709367118,4679299420635788317193889130592243859582825420521837585695675653626136027294371485888921657085442778997038927,38332820853848377894452339757811661697702505844914893502018989928320554654926944722981014180911275507667607592784,38332820853848377894452339757811661697702505844914893502019016868181216835482394577771986192934318437784684175185,38332820853848377894452339757811661697702505844914893502018989928320554654926279946733748414075779283555669090130,38332820853848377894452339757811661697702505844914893502018989928320554654932926248962046302339342639438869143379,38332820853848377894452339757811661697702505844914893502018989928320554654932926248962046302339180490058390150996,3046561925524084702771428501789599561743435083939687577156069533924789341059739476146138856653998971208743781125899525973,4679299420635788317193889130592243859582825420521837585695677481484442706900991953940790722012667854947721046,4679299420635788317193889130592243859582825420521837585695677481484442706900180657559063097382970954977746775,38332820853848377894452339757811661697702505844914893502018974954505306286596159603782689974139268372963268861784,38332820853848377894452339757811661697702505844914893502018989928320554654926279541055840943658175278370485542745,38332820853848377894452339757811661697702505844914893502018974954505306281150312667350786597952090583506626912090,38332820853848377894452339757811661697702505844914893502018989928320554654932926330071872840171457934543760236379,4679299420635788317193889130592243859582825420521837585695677481484442706900180578323644371581548801896324956,38332820853848377894452339757811661697702505844914893502018989928320554654926943911625198030560150250489274015581,38332820853848377894452339757811661697702505844914893502018974954505306335595491374700940752091901669598266761054,38332820853848377894452339757811661697702505844914893502018974954505306270257953693592398940193889223774620983135,4679299420635788317193889130592243859582825420521837585695675653626136020648231506964340669090797205277744992,38332820853848377894452339757811661697702505844914893502018974954505306281146989435062427353170237432332585901921,38332820853848377894452339757811661697702505844914893502018989928320554654926279459926202527723291980477373718370,38332820853848377894452339757811661697702505844914893502018974954505306281150312505051892060704010076253314981731,4679299420635788317193889130592243859582825420521837585695677481484442706900018319046815158218157226570391396,38332820853848377894452339757811661697702505844914893502018989928320554654926943911625187149932499710655537979237,3046561925524084702771428501789599561743435083939687577156069533924756407215487192231076514814890753055711095795614850918,38332820853848377894452339757811661697702505844914893502018974954505306286590842691799550310647779247710737112935,24957435293893301885103542286660399609802220207633920632089484860190986515077981760791785295679324213877666127429622495813480,2743954517935775102421125473820496109607939983810367169313408156718379555079694226063609936112303812597698566270971125609,24957435293893302142006753274596008722370341680181947452307041498158505150305706684048335695014227098501723255271979168669546,38332820853848377894452339757811661697702505844914893502018989928320554654926944155053733400266425579795713728363,1310991738580707820905958480790085490000293360341423568955838983267352821898185269806399675855352472473055739773243554743111361086996816727220076,204451309927573929042768218412321993603499787940937077817856177126702073995162177865489023753655860146708455823649658265476898669,24957435293893301885103542286660399609802220207633920632062521621911727147416378388803666715479410900277645252946984295309166,38332820853848377894452339757811661697702505844914893502018989928320554654935584704963519654399271146377338527599,38332820853848377894452339757811661697702505844914893502018986935165201401237767673907195998647002926550777700208,38332820853848377894452339757811661697702505844914893502018974954505306335596820602696725669293133181751511850865,38332820853848377894452339757811661697702505844914893502018989928320554654935584786093158069005952842166343671666,38332820853848377894452339757811661697702505844914893502018989928320554654924950313060056026457069869206098517875,212692057483963869696599878874252484468,334985658654325047818636385176176566133,220660528963983539463371422983892344695,2700651025758472931435493548140735050981240,993848156205877428237341806108847068824440280237318011,3644632099622890358545768161148,26286993318060046824709813300207485,3046561925524084702771428501789599561743435083939687577156069533924771380299850877539510097094507083896738539996656541566,148112887547411795972980754703655199046873712032893758155765424005,360820133009094493633250073035625753020907086881361443500190330562787761151754124663905771534253172492852310955553420644590919559,230707052462620752621135574225434960079413193092196814838433278951792444972948,2482854357758986126367738331466452502585237,34235115409672483733108517895562385371689488372331399348522841413100085146,29856974723795764439373782738968476,314022468434725911711653981218115735671618279896726532616693680004415989640296585533245231244846099084533329484160995,204713525334435379373017750582583402468,41966931695922388761865531307934228137958648673538140022643120751887327211,126832664939085286378360548814496705417008451111292099341758730312274795950191260339806201,14538482623079393946391509455975534145575028087918174201116130826989641299698804008618476050156478417244039894645527913254131508258643967]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 171155357186719635386410544637404294747867880605493217995250879727962612722591961161271867609979247371652012864407879088061106236888030200133957664353300313789008190756133536464404200334152609782560122044470030724890955615468343399689134167974258638876568913957139848556013956324475540240756195614851828583121298254080795685522976695031364423869211411837218640611983842847762934262624766284363243963418566160276536898543088809305768357396012170319199795702520155356314704561367932230087384368499260229324580406929130484214688511229511899873191114390638513640220922770959203558983490742019404380012176016775381069959728065345789894825088133854726000570523709052658722827256178964826884773861363276588974495446900980899749791570215427840800225494893128113456369163790439535144773938694589221223936277915452622320291785943037018045494576463736169140569341605839286732978466646720826494907849909625839797261328772457815390785208321292741574732500133917227764960757776339385687606314066145089821544886993469618966649344626541430934771542395977201436842624832440662306021610441178006305239023851993880562926147147454231691785527918575363440835228079649950178786243273375978360165806522803672378381306604956327322142866725594540905085959584127548207330830927417965548927670755541485385408796712862084443309182471278490143969905873115532778328439792578451738198835808420942740231381914253214794845653398686724677729241242426931908172149450605981955018813490892122709869693533248052179147190230191723266090081926638494076747431469765822393680088692373394112641198889458186871533200339669215230535336517368109705575896575613953912463395649057773432181467600074618186921428314241643103471062234889886690914888126440455928661453275150291335203259304616548605756766880464378649559645487315158388227041983820931538647066229311006964884082535907891853284546150722130535354801616325687796635331902822475228335834618238647498688472311888367273674840744676049990849461586528421411293313755021559142954047665130588603018960753821650347185347783244610553837653172393619316179884860426856714410887229317169974105781636661852813150116906444667101124373498580760563392481789295894461875293339405793824775432142798827119190171054575983295093005139266410402334003038067746714371167350315429450159539413202237317170298762707893725018762807129459960024103675585905680157481927156588272375855424927744848697845605595419111105983010437400390945785181415875760571698607339276141995666734393858509308807017012520562055015917521796142342355377844362234263848516575769898079616809461630664079467105831332406086517322325240893573726351868881593565913126163827526386385355782103740426471178519097442647964832924772968963761976839762204136549492576442478089075368923076200768756582999123176566012978783723933778772749076964262539693478318347504064482699047232939629717117398941544234772941917982217330094577051280913937772705430319458808331163186441095048225856232202809060508894218044715125528318355933088124919060161291825450372962348224232356476148451294715294383349835398821577764)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [21073691127130314086313233803581650882438156920468264383295308835727847424962509769915858247130383874297887774056009775030321,334986145461866096400999148781347545138,40242826342709977006577748664557666,42837360299877385333459056964804708,25963385919706884966282868449878118,8511596062154764362628864783968754381172085126153619209532540284236260795882849676740474423058573,29856964834787577542187751602299027,21696115886713367581569410883856090192613504910596813965336754,1456011563397275867646853891304893520698164874041179688449942082396341,980516218044207988565208047798,26936278030309866492907713909137605,4679299420636222197725116744742934477259060138338223656854422425740211690294055571346130463895411644445073736,454392716773027686794487133494538858351523445968574846310046408512279583177554282712309801478860214199542285064053068,7185003521376989461186718621927837405915550665658286826965435458625869,265862475855098635551324653110103122257,45369565804848620843757782672463990560972138219632530575255273406123809265150978530120182848222300230883984339565976242725202,212692056859965926832136617351583408469,4679299420635788317193889130592243859582825420521837585695677481484442706900261707962058978137132806487253335,45369081632996479548361381076222838996693524222867620792894594646239014756293592451760815529061660756345481686871071839592792,38332820853847830447658145833494569295269852485011214008539524985803803403956209482207232003789545831573621940569,13384332785133133221664176671780574043989376049044923735253052196579050199202576433637295468421466,1069691426925276478632840241499,7339766774710786916783191543544501152110346413848778958115083758155600163820440182553153545911739041450139996,7339766774710786916783191543544501152110467741836705926821490444403901159007942704109572331429568477418070365,40888108580347524619417272118039371216415464636837946911355974625324675177942305059352646284718656797616654885214,4991224191936953688893709975346602931691340898051507191327633621255529748810266535738023839920137105079116127,4991224191936953688893709975346602931691340898051507191327633621255453512267796287675469085070614710339084640,4991224191936953688893709975346602931691340898051507191327633621255453512267796287675469085160706496780149089,4991224191936953688893709975346602931691340898051507191327633621255453512267796287675469085070630106186228066,3763492480380742175149576855907,40242826352383154432911458860179812,5159836853800137316764074811749,6770979117945249181903706990101022397749475329646093343348002560619781900654930746824538671987286282980139366,3644649027684030514460808749415,334955385490206921682266293190978529004875486304976461097828144130659739057703363046460306893740313663347195042177384,60127369418430766422287905124716553440803270544392087879015644974619154360439716832274784428215784199910185869673,492563410275784838531382518781678005787060392299659983905297996237827444614438356290486655469998171656338241606492522,60127369418430766422287905124716553440803270544392087879064696804548275818663889861729743933882080873219453198699,334955385490206921682266293190978529004875486304976461097828144130659739057703363046460306887694356327643148043002220,334955385490206921682266293190978529004875486304976461097828144130659738923871653314943425881404596152837757661716845,334955385490206921682266293190978529004875486304976461097828144130659739057703363046460306893740313663351594162430318,60127369418430766422287905124716553439898644968553543029286748904543443332177052646757908640214087816893903774063,7339766774710786916783191482836098270277344078594153681073005599511487359897808866000940820871738596681425264,60127369418430766422287904627939766769320201786701184698759447794181091804371554006917143286453793742742442058097,40888108580347524619417272118039371216415464636837946911355974625324675172497787188647346265950790663825057227122,334955385490206921682266293190978529004875486304976461097828144130659739013101872649399060610668877118050472030216563,395289707478435967976068630386304553845581599082121101857201489966258746437982678208666774869267121105762038975668596,334955385490206921682266293190978529004875486304976461097828144130659739013101872649399060610668877244164454930817397,40888108580347524619417272118039371216415464636837946911355974625325299702253703460963977421013276502200657486198,7339766774710786916783191543544501152110467741836705926842442531876676983243310729871392964799355926354174327,334955385490206921682266293190978529004875486304976461097828144130659739057703363046460306893740313663347194773741944,334955385490206921682266293190978529004875486304976461097828144130659739057703363046460306887695389417373268936073593,38332820853848377894452339757811661697702506020164420267650194576220103152385432445939919101204182399296987046266,329669233399475294901120409456166216059,690804753951394562068161439286520816345182197283016052856672912352921095989079845517640346524496222134731944658837884,285804709201811064169026026941120455037,33103031852387927499872723498967422,24957435293893301885103542286660399609802220207633920632062521621911874266987570540220827430152397078568189166860695498760575,36175377190621843296873086366920133368953507520896,3479275619725248328994404160306048305324990850,4460688102808745235149595802857950492928090499,690804753951394562068161439286520816345182197283016052856672912358907406695587223870602639599302117383242644354867588,4035079456979229408448356684866477030962673681369541094356452527574128289328711436170821440735425871920704774277299282309,44045426392711730179840096806106659304309947129084202630177106565664331588802267596152210349158894202321803168061268487676297,45369000937687789332472437099309433989627839005943920075933804948807611087797977594525304719001093255978990051639659973419402,181247613138379316961433487673020405765277484491147,157130338433506683903088477199329891199830707315084,5376638963954068625468761817151691809608147842905786453879041328816446727879688164968095932959093728285310410594868896142,270801414923405202415777036700581374083844567437243149876168034867997222232304883300845212468536412455457920787556820148574855567,44045426392711730179840096806106659304309947129072441833519327461277802874969985920881485831327740419909325489377072321241489,1664287923620950975713233509933789797460869917592789395,13720589426028859495853630526280270742674374367011417995456445604783278042515711940042045385562861310551563611781489697543146671439978900,2218308390974365339195726718947370280687029989382672583742249588042903595009915141643799434708209127519964577205406388423111244620181,1414231471828766438294231910617792212138841411641077813341106640363155875031129485821803390941274264544232885162557394944023001670040,2795023687351494847228519406464601812714859066870560939610886902614696562013468191238550882780911278838801986894585745285328134054297,160033171213465310169184384862070982666051435588552681757304563387128030016868319068164022931561581112433561984038519866102461059193850929562,66690577303360200516638482261790904947753847081882024176361883,69726994941171829658781659293348909553763483192231397532434662735501121785417259569987750053837644190,121319087723320984968784310167092935301088325771679,1263271719916741504847717972698755879936416,7871687354483501998499691075807841635354505588774858236322,5538029581334500423520980776712976344828198741991092953710407427392557582220316010224416497484573904193502819619050725795,22124952775017104152805744060629058325168169380,2648463604698016819374578202661668431648409930377264734629,371650874001753926678478307204511844532107547562083397269290973473631172926920622110355049707619848733885400602250637703288824230,2528961796748179754042277939428892933464471684547741166579574604331016421031001746162185457340005497575460612848181414985533250183591,12357672544497145734296800413164801847733868153952058954694716615457524745601213300581859149704916099297052129216057819232577090958238120,1536670218564055372732392856860502672916201582291532797797219631458911140293663273843811519239738886195025379574679378209438159890918906508976554,23238318483541280446175275881047904752504316334,1619390227322228322839791647250633950893445995560378802,60127369418430766422287905124716553440803270544392087879015641981463801106750540351128247025268159944560337854900,303082807254484882779267769953964794293,34888101785837554388552795756536246,1365000886105453913949863205798429324221381430642942391,139213606577682076026877718164925830325994923631033,83124298388952141556663842908199213537510191962850669819499939842944384237409404674344805414399378125731984941498,212692057483963869696599867879135683005,121319355462937779869471894168205012327970356961726,281816538684193284142797183596667249087,204715715824816203021845010916611596738,993848156205877432226567256593472214488081452176089539,5890275649405061721445153041366774211451581862047893030812483028878507373953697608442753000083432299280048595,41071340274377857557348597189800727646261711163442442659511221980570477229371288807942063060634423342077029694903031695516124,48253138119926266089334011933995552603324160592513370097986678521197528973742313981770366251843659002981141029370,32360602589577668546606722041898532415838518066860285938443778687231496061313389535743]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1784946916541498307366958135133719647584876676782219272207538037830335752089706284289545166526677041043807152393327245983320989076611322214383076194978947182399775081199100165978601915713702252330741880439316813372182738017924523639279337546288659258977800178290239383560200913375325931221314099798452559190455253170836564864376926669708210389640310656049160727653433635749320237745425400963149340893000071464060945759190260210734482005364166699235034931732766028726473624166025767515884279305051510170468282192238465531818263150778907186584600337766299733208856886563839554958380980173876002583030060274232126106475724568917763384755176144014193417794347267932099999171530696417409487728287333816949197076149572843974430125201535581010713606920986954590629528672551192344858449594108303451940436792591693974619475190625042474053569160599999004647104794858117599004277761083838372334395658767868896394214424865269356957692441259919232931050777316362933033469178707082410179197955945609518416572851076106755585462780291085702458834473927259888288583130232118623733701234249904085761584339613344430486893329177588334565089575923465189565377762639287243453806580866654865347373180322621679832950209922027224325677907278467440359714171005072314829935325539157249209760367624314069020733513022840234942568830988551687092880796847148106493855440257735993539038272956343976236111807229797737166370250336907016877843885569718844158789159460351881862738726323500434371136009185355986647310828705286812721451033650934617728659551336117027280991547605063363553875849621381382721091388322176910441516203183856991198791207411626961145880258565951186436689939860265850856498290777197446313132354375741086665789678051081914149417131013242221057637593037501617941304016635773742263012797525775444619102781712645742378740071270731899969914024428893786380783350014092562915949820036480492190096182487869845254579154529490122644529961975233802814051704092708213174239099698305653975444696249451394120094941815042927632432652899092784452672750056003885787551931455084145743375820532220654543061196354444603391138339853893041613259543995624152830592451102647126088527802366344390181864939718382488649131273267088667627817787016330750262215643121416930179558372999686444785100074618529174810629398647595949151971708250657306735325363215759519437625300989298056138608540080462168579747517438612650020340457842960135593706405242874978148931886680401139160753635617889400795781139857323170495519797854154067553517867061915217453388344432804045985470046351447269288556068275217267084924986227868692045407266272284347120878854044962992693597571181038890169134120936080062619952851262969112708653286052994393953583042804300922915862253549847400050731724707575152599351882673901950701918470014129222806344821688407650606316633234727855465507130362973316652416515540561668010421938286500894727628788318907880682619506672773773909121383046958891211330111151962418919254333292792460784604490895128495771028299067996575568147065884291341221775083812473226492895710093532443543162443065116881392076225468521647391871944369319487958520543080547921046731670568253510817953866460153172334188216556641208377590789687618938999904967057362644705752584957429937579943524033420807595641376997423318188064656)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [26043505326505768456881824881746483,3735373236793222212769271627035681732929409514817678123586867235688317171925033585,40888108580347524619417272118039371216415464636837946911355974625324675172497787188647346265212758749297978221245,37684225300501149369656421643728872350534186792218558164679430464072824320082633506049555595423983676358171998714385175520085,4115958231862060898912006984740517979122061485173014832170632345366942407740188244456081445846556652959632261871317394263,2750661649497422018762929122278117093625267529947706258550213769738869301174058160986218662390941507916205472146230261361671252583406,395289707478435971803991107910554008232770397971452075143577630562408731358351206659389546382189364818994237439845375]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 339104025921209143587582268854878721863732338903148744679014591345952090801290912632333142116369112680959598819619771686849885215240984175579743139187246033402471722896730088745774445957795650344840368615158212149717993387294573416949697463817437162994867645308920631625963307722162912451314120498924788237729450438642531096793470437066473950502162722506340194404485618665602632131312743797905225912330803002103714483251757013298787012523093150196292900065622264845246732635249715568054854872660587174920927998710806699146691154995083960073682127937412211695177522149598765716857734201484012038210880497034458309799436168014422130025314894675610429563323476746507983103084867990317754322614247462169845201687001940730111054367129613405839316307851216441144779872704351101533335488584148690958605713939883033484794832526142448865643782304539182101115668715329067096484506836934434380035773239027128953292741965051113602102966727411577769742492714736776146975293381556260276651419175992480258586024550646273382847326583796030995555244082653110903704164953764456698423028842095451438091193746395565616817772234354757355259359707373655651010168982520776671523949549009527248158752779215909992820246546788001009855294253587844872111279937432175511764430778692577762702648019922262881728908520845978083370392848409784590376189306313120005122323325747945760262720637096144091373992329335635802020310390992188725458687031879138716107372232755712364016803301889596277289606738473605988127031866162412214485294114233991337278258691748520633624215674927979333472460358082330850747893379361152418008402991340908133543229532740418469641461707210129132374715128792513966120780412316282348624920269702579993763368889464329726328621729225976394280380803281437354951380664973326725581675027407172436581955161637891977245745225908398818581241339228959152402647104161108084849265165136991365353783294752641861775118811277454260451381947673978394776296781504523585808624605653970014405490591694960647719369645195104058481888010783362805278155997528619058734965551989050103723747501784460464123521616432813647239603009775375747060505951271000858514187780978014404540707510353310991866055220924660936965390124904150302223791951582491235514592550711297662662731076671544541321044388631918872217266762972036656391485397053371915867154186008446831137291780505966312979960160549286837233285291687701035950985560216966429005231132013864630182703629408720962959674398923986605286376663208540980819275527363654899199211077397129726250694653662473334748228437955147074535538099145297950545951312477990507136604691047116221610666523937551428193513065382383718994557454455700224489058591299820625990817115089894365925242027695843038858940095321413234782629625671115978441245)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [87771946927980509079741772318803764580159914826278272990099833912461644564590890125883706895333696515,30830530399283614961624373072929796,8141520309579322099532886189135858684787491612742204564486,5527942667748223436843184956180718270809534842848935937711677468074190195807197751816085160600505555719586295574043927563,48253138119926265622078683269570739556720002528298370685413033262536266013925136323949582913666222731084955755535,87771946927980508229809301536367947914553346038424435478098822232395850021556844711736318619247813937,719027789234016325905335471147560660042229788935484051430792482234756335308952779872803853773776944735707,72303425143759087149091587199742525164179671260578662739743288977550210665009750162916386574730475224564039263730,46359788024699846348963920201175950337568307715445864297304647145978547732655818173056072656762247121916377792709364082124281,13986445754297426359344627780341251689340225487237181137770589642193611978117867778580857616731883857039051350709467930881188657589576470860010726911]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 504169833230731111393329016609006238834850473059358015519073584090743510484071402937306203851656591798506274840614301161516848650916815780354904916407432375401424581365521138580871860421482568729337579716244117411508117487498552410685788520644841505145916504364583621035862603558047383004652284204573088037701118878108240876256361187337685653806231803807544795005617465128899045946823774519832174090825627510136156139915607230455966113182230525626598672538716130168309339217118492247006548232286300720941192045028396439847574587955426634273694431217453768579634721220468667548581367160910609356706672800623242837655319329822746110399536212644968168163453644980300153863958236901098565744534039809375020428792647844200532507439898925952086956308471270483728025566463453519439067552821647620106329808059909541861005754341728529067163807760375952856218912977571964122474156046568885020875388049552160993097193806572192461528375770142699707116928816754393307051206834371123383736324215843225932623665362269686127310451646364219211326781051592233999474802977844532982810407161069223445893903759668503222327371399513455086870182808839686630360733932167167832567973991527212006614734286712495385581818912641561520678472717970674382428570909355810501823797202358429992349453531636957834831092514500342136301732837566613719982144480851581241981838824007832525083089922853622841257877188874144116903399623127692001730432097813731719746315590314966777161984901866816068767244721604861253899684671104777075100149099115541705190151079421027469881038445084924314947416341332628615471508569419484051308031315905207308624026980598249173531338850705620322558036669976248690304385606418416730627108192163697634421301139057622954023764047225879052583813219562159913217264021797257709196609613510880982902907817473953294844127017008147374494491063917916673608781376615441191545948573468927363163682066374557311430455797624489334182218371579146023355058064830090865107190355395982156637116003891627787314516245193223273134493814764823109123523787059229869366474472204126351759120173913428351051438290516963731297213257178230630655047802752387620507729038616866267474298986193387787402667969498192235063481870166594659680219871724050996139052073306373694444453587851873305935941539300405975280756345040202364685842720065536641975338675906180938513773045941874581379566434727233266164433911088544940537423848199354367422869344383989039393812242153079560250736290038642776976939801317145317419019849759973555592556066654301310245995480858465458167378769418159875247998750246142962066107570768783270777737532324812551918306490571845836702188104855813113007329249913694741117629133955004603538183239941023039377636184765781683155952214097859257769063189656823845360842885686651459411091024423427092)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [93181836479570497475268013209216162269107357230769,45700951176898578687081239900834254276185888335857310752632176037443919226790156953229866587768668751647442348907362477254322,29208918073456638319475421128959668,2482854357028740152465647364524919084033719,26936109645076196025618161952007864,30830500677841897014108343892354745,592299738460408365404495574625083291993672925294602227391185489988377976606312837530776356521487761801999332241680061,38332820853848377894452339757811661697702505844914893502018974954505306286596159766081586929238861986692178486974,94907467507474488423020893482681347062075699626710331273902413113243846356032803088904179183526898065318291185063232497677477076330059245248,9119521700719082401640567772439556530761258299784709469431283808779251030434654750977825312151809897057593026,621851243107704228094647728128270665998858282925501948396171061113640120805275826564487195934903826119385234049967816,34401264526974473646414918148335306,42513168562388296929422340031817421,4852119457467665329393627747328682328012168605823626867843476189859953730508199085784688273553882963677398095909741504211,38332820853848377894452339757811661697702505844914893502018989928320554654926944073924094985659617761227446527700,18536639148119200318286690917565674425873292605530851214134658201679307466092040389293853397490181704132156436247325415008792969184650967,4912447133983029388669789578968,40242836255903469112285819234068185,329669314608361219262993334145736156891,314022468434725911711353567295993132627578927881542807568539442827307469501214604212236593734884090259403581627147998,3111204832559437802974294851945235569068177773292842579325239739656333675693516317325768113162747950397810950398902417905430302926559,4679299420635955199345627541749498701186770960690512435853141577001160761954404320856673592457719175761209072,38332820853848377894452339757811661697702505844914893502018974954505306335599479707804639444215651667275409368818,1480962036369759653480730837909009407911667,42269591506856349295597520731350772,4679299420635788317193889130592251097140569456676269326165385450991232824027902996444351532765559536622872314,2384766726542408392193880989222294662060612524397900205598302556353403901698987429683656233817425036635568460251213191798673710884603,172635677713472465612088856274672119011669529073134156368926449753764419233571203721981332396267217623554673351349049084340184831,9048176972784568508932513382222624172086882228157739542276,33055370911573847314008937962392780595778242563908823209460898941558879764724111190285313228865497115142100083603128178550533,4287430837577995123134490945414407855252064007385719178610188228970347434783721461870098187177451699195631999635110864647,523346227616718026783007254449831603517660798595394382612321858578696566485145772879241959833777756773239145199937296,60127369418430766422287905125263003179106623032280442213237822365737032577622237589205871493952877613692827576095,7339766774710786916783191543544501152441805486375987289906927525883133487516386648674804810095097896119674689,36665756832581306436978679590711146373297222077351788403636435744110782327,30831689114788491701978873265039224,60127369418430766422287904627393317031016849420140818291555049591766056122232629149988333965801884619153971718009,12359480894966119806932607741258271276365461969278984923003,53011559360856856585287904925659868458706212235686297595240380746885801852,38332820853848377894452339757811661697702505844919830417499072287641803172199146309451676722162813403954241709949,38332820853848377894452339757811661697702505844914893502018974954505306335601473955476219452001264983408434587518,4714342874379803979978128140159,38332820853848377894452339757811661697702505844919830417499072287641803172199146309451686394012326365937291863936,38332820853848377894452339757811661697702505844919830417499072287641803172199146147152782182258401732496715786113,4679299420635788317193889130592243859582825420521837585695675653626136027294533824401167972738619639775471490,38332820853848377894452339757811661697702505844919830417499072287641803172199146147142882291378034801380266452867,571203542558079628563707169261748518015481618716044627160117281477432458670966552902422599671437152331652,314022468434725911711353567295993132627578927881569770806818824869452188977593198552939793444598600007697971351234437,77713256278241229632724327875696175805666167003699009719548539347193283105590660612475804264451782607064426194822,78314483179431330939064034908474246084674341736219539606449605835905528616020000374002511208038283395040601548679,80569084058894210837837936281392009630954996983171526682328605168576449280130024479727662246487661349951259125640,79967857157704109531498229248613939351946822250650996795427538679864203769700684718200955302901160561975083771785,4679299420635788317193889130592243859582825420522440236511117222612524801293841102223151734798784060190730122,79516936981811533551743448974030386642690691201260599380251738813330019636878679897055925095211284970992952256395,78915710080621432245403741941252316363682516468740069493350672324617774126449340135529218151624784183016776902540,9853441257835905293508650273387027246180058675085651752203841770663157459857527286968631089697928593293813645,9706657346412540716765557736087693681969078515778881760284636084942394395787864259252149902298880549354317710,9633265390700858428394011467438026899863588436125496764325033242082012863753032745393909308599356527384569743,9780049302124223005137104004737360464074568595432266756244238927802775927822695773110390495998404571324065680,9486481479277493851650918930138693335652608276818726772405827556361249799683369717677428121200308483445073809,9559873434989176140022465198788360117758098356472111768365430399221631331718201231535668714899832505414821778,4679299420635788317193889130592243859582825420522440236511117222612524801293841042792358442633705615660263315,4679299420635788317193889130592243859582825420521837585695680769863126701432557932041123404402807469263398804,38332820853848377894452339757811661697702505844914893502018983942376204816903275203873296512893879071848941070229,314022468434725911711353567295993132627578927881542807568539810713049745337742597779006361254209556267462120515413910,38332820853848377894452339757811661697702505844919830417499072287641803172199146066023155860009329495144329750423,4679299420635788317193889130592243859582825420521837585695675653626136027295101731867651777575450545756415896,21073691127130314086313233803581650882438156920468264383295284149944949399458105312137782317910862370461644855805717298390937,80118163883001634858083156006808456921698865933781129267152805296560340400723524341297123369178849738163388262298,38332820853848377894452339757811661697702505844914893502018974954505306335601473387489518758544218471347943221147,114631144850737244061964525411637884778882709668169269289739626067673255110787142953871251442686392052782443131356718230862274169906474887068,4679299420635788317193889130592243859582825420522440236511117222612524801293841042788729008717594532916602781,4679299420635788317193889130592243859582825420522440236511117222612524801293841013078170132029924771851511710,38332820853848377894452339757811661697702505844919830417499072292758040162873283765651862284080926632891268573087,571203542558079628563707169261748518015481618716093673004832134866709235355505174262682554337365055350688,4679299420635788317193889130592243859582825420522440236511117222612524801293841032894883052830828922316892065,38332820853848377894452339757811661697702505844914893502018974954505306335599479788954084899450899447462800500642,2572472061417274668739408423288775742485126577205598679601475115960082819126746248240698951755267199017292974026618152867,38332820853848377894452339757811661697702505844919830417499072287641803172199145579166085118235271331518968080292,79516936981811533551743448974030386642690691201260599380251738807848094890294184579770416425592348950187212908453,38332820853848377894452339757811661697702505844914893502018974954505306335600144321743107151570395013666480170918,38332820853848377894452339757811661697702505844919830417499072287641803172199146147043838623098009809788894029735,571203542558079628563707169261748518015481618716044627160117281477432458670966545647244134317995040286632,38332820853848377894452339757811661697702505844914893502018974954505306335600144321743107152898650663364161808297,21073691127130314086313233803581650882438156920469169229888808260437814862844121551631050642465802625760876185769826555373482,2572472061417274668739408423288775742485126577205598679601475115960076830988538202547115086209052256005314346258712864683,38332820853848377894452339757811661697702505844914893502018974954505306270255959202422948038841206942198535399340,2572472061417274668739408423288775742485126577205598679601475718807108565893706796811305328915469577065156820744141907885,80118163883001634858083156006808456921698865933781129267152805296560340400723524341297123370211885420689632634798,314022468434725911711353567295993132627578927881542807568539442830302452043670937970892055911972855764467697814972335,38332820853848377894452339757811661697702505844919830417499072292027289344207832306490583028178082372405413652400,175401428183083481921464366653289968014589962921905,1508504949279436735143652394185156475553450702386725946618007399347842376172023107974607087035776559511845522897967955156825431713714,24957435293893301885103542286660399609802220207633920632062521621911874266988301514134069116793938099376988106808211139569587,656327998529549392757417214007774879102557109729710260483281412209038907211875996698665540124540729188026314140002228,1191613929833533011846217948922722627996605966249868225983195583156934845930587525235689190195164633737141,9486481479277493851650918930138693335652608276818726772405827556495179512732754829779290204619777476793575350,11585384217219849898358202930993264410337462363638690372113261329285346698749752110273769835506526892271663321064515614913725245398558647,314022468434725911711353567295993132627578927881542807568539442827307468609064998266797307636683199075603504951306168,38332820853848377894452339757811661697702505844914893502018974954505306335601473955466312302253065830126497933241,2572472061417274668739408423288775742485126577205598679601478129361309500117493868397266489539591542864928653305347942330,4679299420635788317193889130592243859582825420522440236511117222612524801293841102219524957592161543277094843,115375427704415945517887032990915072957020294230654761218250237681614389657580387333759840275092416301828390534872800411221339463296259041212,571203542558079628563707169261748518015481618716044627160117281477432458670966544438318314703365865580477,5376638963954068625468761817151691809608147842904350809755777277988013046260984549588254131395544999277150080562213529534,4679299420635788317193889130592243859582825420522440236511117222612524801293841102213480328241882420224305087,91052823015155026116368034068554958087206849646017208073498260748143484087007045907718487198186710976,592299738460408363490083757765488640315914096241454225304907493069680060733301898329510468791776396387078211576637380,38332820853848377894452339757811661697702505844919830417499072292758263290107985865881205193999337238020709525455,7358117004477141868296250421153514869515642519166490578020172188217883004784186452851453837636539654936307671,1643327066201616404600046536799015345629251986874542041,271466602492000390068472401481476667453721405272916377181799470353036101294346422419444139504134690879344928882835916591152080891,91606552275892620627278922323405301267458187405936945485064191]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 17786021286164699164168721330882504686786622103024974691468195406808954685319948967647696752259993292356063586929177071966703212523150517450868571184082787881133024667699326454744793536310864190743973917021504541180942297378315421269293497447729056243771226187167542825319436752753594346353961062167575159484885536740583757398110263391869393891062515399727427319849943404349342264565010996495945016189141240081237770884226791536582888331939389667443109238706270268487545264634888184759870119586270016393879637729222336032044616922356889838474065277490722591092394857047931148651546701190197682241873810144862867843953735790813888781087583928214001433273480339425734425195463009302695625475627668906319068816080359187598967839564272950824450397224102880294030065099165734247286158097823076696838756282345549324636905998298402922452595643255659727649383927422552444943369349238117664235792555517018817817893832077597968930000507788327242657405218983444555396358907761788051993016207877801239488030127823572184985600965932839530999961450605537285266704282919267249843551913396210750726491218760305502955600084102443761516351028717553225174086397484426351634114803524466848871989423946063688615382511299953109215847107041488564541293531441031627834977722401648574837155149496591627861916245445526130038745828770759655469952714177300015074673462324624448668323580942889561731314667012899315405352061160895194249594200688059442977320019959229889992534127793284145667988454903214737767646907424118439138391048592982547392469851263130841168827396441368089398190047595721420500061487942787163108591286187674712070392015380689362521113796787377156939154470378945057052695806864734185690711430959220559780908685490724814999001557530876146496674629078105909481694764270488938433007224549614106582083722783471817054323604408528228626043139033159348079130304251404924125958171547679223160385745017921130018449065168702501046467945060166349845444966585635937174348028677441764676390155041487011034022327555162900551189263209308526540598447587241956987009726228670699714080975266035516046823394780953011712520706795924234637768978094434668071448493950301109274806921483996638965779207067223764126786409135093774891025082159413419853324815767182122699536976169239840944015997688040166569906407259088037783300522038924306737126120070733185151779273221569114995607706098499165934642267270494138944526651628376854220360283423063975211291669538057536884415473102266849691191961361811225663114677167507876635849061007370323732952987831192910872031211259599490411775635935392660647478010859289165535651075560857625506527426591617326611532156446412932576740156070361566734446354751276892362268804550234301034028153241981361316745383802745476966200664645195441146031034861928037067842403321630228943057854829880923566471493258468128920969576519178701005887281876287074961064482062987303579122391356208144295470195502398983140232018212800935621732826163807346006247206367150615285909613028247065275886121793565998256647432826414471036221114657630419697566859855407830792520079163453614169932996492496994431815221355375873639478150102408013088589061867405731507932845440417009895508647850100881811666339687432880817253873072572514308818371913587896896330012267576334308)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [109644487566905347530502763331064294846096866136078094519889394566721987499506593281381820112281119011,225435870600851580567897817950514244064049807810276652504792245139535969711875176710668357950409400947746443822034769967942052231,239270775917126611701516393387417414037,7358117004477141868297245796223508045693748018347923623949189239629069400935215124090200017521388071558425051,33950181486584510089866842102811318469565752648388627470109311920031914039252316732664960577070894809188330415244358794332183342649237755721523751743394708729726776631367936511]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 871661238266146508761709668487854648123911739617532659637861086146869708584249475617445095847793186295680737970439605289896120172605200661442020890129085834396682437065061026542968120221544349204112912667891420788688529613383653054070851945610131116985621467700983119990301155116881712355544538084432029487397444559068662191028234047534794055740221258752139257115594065338769680248884042695342293859485084890021485471624510664852220193135179718364144841829012500230370858449088667815052145624598363245190310840905681841672499563166340068759569919601675158938078633367829083727906939117923582090097214862702359688640114395379732552139752656200517458692331731806121200812943757905713594470583527613247241820859052154812930231944272862251851246400146167931577135605526014445923592029045267351180265740006421488391835390410833447008598256418381200551276353715696045147094118272463421188449552241401501203797439968499177507331637228142223569795692154166642624307528059528826410067666747103378378830815337954739530459803666826954296711138337915805644819953781358369652458160912685993585008396433894064401117564985924461847731666428647394827123542545903700752142023498880630724483158046867030593593226263884952552225527737289781032271609584889858681174453946676786303593942256316533972545251179541250237630148952452798820510639583108592520655674820590395698618226154797235810960047817886764185317919482131296638892731445427338556150833941650894157037814070945006936141176763474453600196946630086356016741894723928686025854803870189473363190929004867241071692219987449209213927021433251879691825722560454554182756621864776798747693401297176892496223272351671385287499763415893624315827130252495608125134329945827910406313968439426217075425371748559258124063974535134197884510285474356496564835914653770622986258264099498403782692559774418165811805387662139836083664808573150296579370978673543641864605014183708474456964598151498444240527123945047530034441007335614038367649334627094691439156570368176237996667120446837221640936813558922804688602628344907711516281457931085061798146786752437678958063217298865497998626977146759768975270294705591858083354373839509792270188736809478223332274214320911698337959214955784536544886064773706829277087145611749189507340889964986051537719114333090524326797012522721800687845595560324826237086966997581749300106985893093180992618112384452699909503901879159961357157408619870080272308598868989680214095509697276047256933643468473474974588410410162925485615663219266811624246836970831032236153237871247591919313707814387265237453477861110580608574868539139292231191106700674928505837230720568878948866314641161980740620320276806267794053901626549085835204240208512003305590012990354882085312601788852497286986072088)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [45367538330292227341018837259818410180340138572826767897047468447678752395702304471201472753158075675350193225930555154082444,38332820853848377894452339757811661697702505844914893502018989928320554654926944155053733400266299457015914801805,2572472061417274668739408423288775742485126577205598679601478129361303514173144030367615444470650003564164620496385714831,1633829685685196928285573467598181064318251457938693669186790449956477948728229720221733202592,40242836263158204837813273027324578,281816538773324966971344563389404195491,38332820853848377894452339757811661697702505844914893502018989928320554654926944073924094985659743884007245458084,38332820853848377894452339757811661697702505844914893502018989928320554654932926330151105838831560439042284825255,32298552723571063886619654483269459165114004944555566603837765884761462484148645112493,612003447153057400315821725905969236204151638836440641489938713186799534907503092323129129362131577649270640359877305,6471170542245556477278925146763990822935513468871272183986123375913658,40891863459698679828946869039147708,22149282682604647735483952634833615,101606194911359968583320642774284715058224912293794209376368835628206397310065127944012400048611906367367845807370878125340468134538008177375,1674865130926685626718357245233741771599870262812156541483877803021943391374111553658475009030146170115544764397737145104033411869409,330042799737249488999394019,11388916193526560841173049539780358949396896788761149527077407941167008903173911560786669484851115810896066652765843870541718224785643289029116013290,84776730019711453048571793124480709158436853787376,26936159154215434277492537510210339,5013532239077846223387211578621704459379219963299841298480654418235355943985263282388990001981752677919601001341856623420,4842033775795345615286924574392879096455142298071703630511797981918105694599790825694995642799641935800629880091821845310,817178185066507785842864454028725025831353978047769492,993848159952413515280067432103012531283619866552150933,42593822820947485648512517830519703,611520041609481721311840398255495560084427770393332449005106114751718894121716178801347054786227401239448,12775562340695495497062671386975384183206979589867017710499,1209536809218593556137702405774325082983535626585625066960794419501647679273879931906220438740057714699213,611520041609481721311840398255495559963099782466093996444098405990963909370031313277684722809836566326238,529502791084904666620649706099929235186392629828476749891656824625002764334667756409225902545924146086129429708385253,44707944991061770482638859237072417621675207961058542653150598282292451755269895400586097078279809796177350462711678067911679]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5379166136855307614226761540317835270509442805780354039616359100279781418407412003337808191763574052506619545006894081425597919639228597100006228371543443485172993898097315953475976402794596138290226523025708242501137591735129412770222240637528693043593126930908584675751838992626134575459128891849004034053493914308615650176300691225077705101245029641596098286528229961063216735173273207910519606342523078565406923767436515827151754742857284448338999264360458328598687229184033720898843729280710310880953799452304318058065677184354746984709431892273972395695015760618240708168660884159797240692051249446589822485210731518040727212986137511404830655626132329415104136745256451280790808328050414123827668148964956475202685318756461922621228609082043442749411031813669539929051159958749851986999924788890533020229430637153535990535751395241540537983522015642100865376937260264907812796770724936989433611182648996681863274780122165551503506464883993884914689235295894552861596415594808622271090011031557639815593754562733505907640949153073346961973837165554396292439671291052868831717272659690313722009774042583148153307865156013584856736984155112661042494852674689119883277178322046978869567617699248417904532072837991776901764275648644216052648051986249288065871487680635514626086328548582968639378763618621098233478535281469241528284093211506332843665151226514513750215922054544061791490683151291031858814355385211761027449890330464720291816480123409284648309476141919158537800629902387928096264570303405490270353122523392128607938746161066658933635265465117558680652416217926637584524090259940710863378423165876997357438142869038548711106151361145091788688942002145145496344142913724402899427811975541680952176007195774557987064702403759316876784722693240783899006762167773544173722112077562695668962391484577669687513173511516602075936081107742380793266534956206386433281492386732024861021929870072148451377739909644010768368287288213209435182627293941996330170412827534065196218843162240600217343341417325444318104882074465420205965175622731343188428068400872312376496932854417694965847603124524663781795368429026717368504140579227374807433415990037179384303926665322086708030790667757271301725637853263322000284204962332361528701933758993481909578370015834778879802715078463267663521903619834494283714169987928870362771193625193645214104018835329488692542652121927193441185330177848123753048202855943640253420242240061468691318509834814502849815505550213846449248168839984554531777927758649826010356272339840080457003666672493332677943656991885586316953690432450350661183659750819338974565897038776965711077302951643459963302833626330913150284651722250907003976871940271019204005783974648180098548971009778134857830020585977975775834367120667180907477542614614399966356245042465344803382991576566269379056656604472257207028246147216016840283732338996)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [314022468434725911711653981218115857184767585599703583425787789144852486996438842749208970019097720186266207456963615,611520041609481728274487369368355114090831038389608434659698362564623782456480846532957207209539914542336,9112358713291313071725374434225195049689706898720472998084104150399027904420376768010517622140171,4679299420635788317193889130592243859582825420521837585695677481484442706900991953940790722012667854679289101,26936159154215434277492537510374670,6807835806221321090091830629782517696235386778546748923879511405210905,74648442579282437715631967601266150498257122654215904832930805140017040407900722213063411816793746935,41038415305645049946002198876233888786167508319946686618583483535380619213503871282139691125350325273234111573503]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 311692882936233953835670565236617422703213456704458251499088111047134543926832373551007727254392962548410184663322279438998994521905984652015127637266456416507310225396501855323260724632873730583726125419391070888781971443472447613639084456002935976985360345110013368075782155383383482996459249601768335096201598917766032580502245372992270681957135004158778515655741302759791456345185363236129885612577401899163917270391307052614227345500336509271526989381705236174491828154091915257551076892884959831762200892676251969448818350876099792823439909236128298448500012019567726707687246029721075250326035282803611683517563750204691421276514389920123278307233696159044971295799034712292068781102006500289334269535266661000200449203076412205432792437961100117061815439311345716775571697220610991703957391227046331540902817519492721344022231400722621241072708532144981478331051014027323663973961954462535125158185239922388403662445279201006222594793905312939619735112734904186064889329840757853070175048340521423960679846007072316426986632081810307476875805931354664930876735529117631141297298060062834838064945200675724531746525863350938172115095075854173600750743577090736375418442332982484742417096805942047020628163468379437528505339378356009503583534055887317811778246845964072737056594315826130766460751926500850145029000929141829392327046921032034614046014286950105169679418070140230683398194580281670083780105079880075696944092161463794360392319248639394608083307348864405858072921918006645926608379693007041596843696365721229338610213866764272969694352066008344474046263859786613767543766709309750896745213754678111421228843278474317725087443015195833891887149541507091778275899514393098541972337470691165937948637367268323420775401049630002848821079488572502701844090377994734854480996833013398559697879376122227073117151160999857142746776349463766867663739062933669771747822526267636584119663797463657921233886967199894579317417467846615012811764453834683677624434771003725511387313234590586581756294257746281234955198112092309127907047499320860784181808917726271181966182622405438638736431759067653699486998134428362870317994718507879640725082048448618252250312275904169298180421712183835637440993683369658874413281649725024435554225121588345421977978745429360757976820519899121363237803760061433802278983870666351830444191710995195024558878873503327699441239864753188447213927861593427788817672008417036370477514870714129234606446509907955037180347003510364871520491791342872640588359497731363609778131286436680048876023724804399446992872789944337682991684460729250557747008145539574217744002345490816029843670881621018081362846008927396325089009589189749286679289022117230878466771907067494237542421609061842381708098767588514015265987276969511862359816213703184408758497077)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4679299420635788317193889130592243859582825420521837585695680769863126701432557932048377254540458017702391405,4679299420635788317193889130592243859582825420522440236511117222612524801293841032885208694434552333723610802,271182714410918124272408408377535508147,30831689114788491575878083698667200,4679299420635788317200852809502458715865348134969302251013792001950220711257702577329849542880734021156974382,314022468434721427027215530667987936633091450750226483413277625661738739352420361325584457706876306048752865618538287,335774044463569556971054438253485448719234001159112416189510962611902431323985387045745666767693731655248983978121659799214075699,22897771211847909216778321472942107198783107000128490882855495375217737487703322391330110786121825044431490095025053899997340479952891706,334986226591504509679947590439213477691,175401428183083482408301623105602656685133379579708,7387815280415060154270841510026186832458262745965438868915103176961868,93181925709779863451021857456032327104740495634254,334986226591490001536085705251620564943,38332820853848377894452339757811661697702506020164420267650194571103999977072849439043727218530716490857124573136,4679299420635788317201846909525539985797292339099188908996103394603317505740679604090069565705402292650487761,571203542558079628564678577822941561338448510279362154799472117446960337288796729094175959336844475346898,4679299420635788317201846909525539985797292339099188958047933323724775729913709059049575232002075601917816787,38332820853848377894517529882833223563651418841900556546979503184800090176180647768354522264638995912546706370516,38332820853848377894452339757811661697702506020164420267650194571103999977072849439043721172573380786810125397973,38332820853848377894452339757811661697702506020164420267650194571103866145363117922162714882813205981419744112598,38332820853848377894452339757811661697702506020164420267650194571103999977072849439043727218530716495256244826071,314022468434725911711353567295993132627578927881542807568539442836288762750189205359433530019338942819412582959525848,571203542558079628564678577822941561459776498206330861206158365747955524791318285512961477166280443277273,4679299420635788317201350132738868502728534648196008652798922956540761437577854246448927803714945124906676186,38332820853848377894517529882833223563651418841900556546930436385074716107688889239670096247272731848982269112283,4679299420635788317193889130592243859582825441914602083453392891980468747201275536574120836603215236730826716,1674865130926685626718357245233741771599870262812156637828324023548356653794474797571701804940258966856859935873273261990804149350365,4679299420635788317193889130592243859582825441914602083453392891980463302683404831274102068737081445133168606,571203542558079628563707169261748518015481621327466074640306749585570441723593377663468352503611136258015,571203542558079628563707169261748518015481621327466074640306749509333899253345315108713502981216396226528,38332820853848377894452339757811661697702506020164420267650194571103955375582452377797444147094171194134112612321,571203542558079628563707169261748518015481621327466074640306749509333899253345315108713593073002837290978,38332820853848377894517529882833201319809599047345253366856685219666553396056990101852242074695768453236083765219,172635677713451532995371632903317937880329082019323605865923551206548765414643211819909824897465042051608436283530959931918364644,38332820853848377894452339757811661697702506020164420267650194571103955375582452377797444147094297308117013213157,19535204946916263889429890050798427530495828069524871576960851235393158792752073162647343045192933785997757103820010762576818829130837990,4679299420635788317193889130592243859582825420521837585695675653715366235329658860937977559365638808806731751,2572472061417274668739408423288775742485126577205598679601475115714883532588203976458184476662242393512390159973774110696,5538029581334500412322257266101259408548599094854036522483592805125213017363476873256938347658163535246054440494272983017,38332820853848377894521608431302148716886542595798980309271292890338783617836953437621182154195602668262984364010,4679299420635788317193889130592243859582825441914602083453392892604993058599677147905257131222919820733427691,571203542558079628564678577822941561459776498206330882158245838523779760159344047333594846953729379381228,172635677713451532995078011318940884028933382281729725266507493488384725762769040861010115124629026864704134964412081863489859565,38332820853848377894452339757811661697702506020164420267650194571103999977072849439043727218530716490856856137710,32890106919376285072526530358356170130009295073562457175888323600610141911756050847711872429031781884560342107252587151601647,38332820853848377894452339757811661697702506020164420267650194571103999977072849439043721173606470516931018469360,4679299420635788317193889130592243859582825441914602083453392891980463302683404831274101330705166918054162417,4679299420635788317201846909525539985797292339099188908993110239250063816564198457552666618081146942802472946,2572472061417366413172560754228604358008415694762245228459177838590202908543899025852706879732872762539482351960263340019,4679299420635788317201847455975278289149780227453523131173494512481534688261436535177135302798816075292192756,18536639049965279524125267769071818970368121854947030682564881794458258330776890628941498132968698978098559453883248270331264128709144565,4679299420635788317201349586289130199376168087829601448400720541505079298652997317639607151805821536436334582,4599946617810740651236318179798739162629486396710058097880840165937486280202978025095835281242470196099517106922790694903,314022468434725911711353567295993132627578927881542807568539442836289493724145993219993232152328167174145319846916088,571203542558079628564678577822941892797521037487693946643239844980284033235262850745440142695699144880121,523346227616718025415975518860910457673593305383632267623241192634973014958929544016186041484506316215254467846713338,5538029581334500407839213532692677023967302071878267565557552300742035204187860934603571645005623615884499351575325683707,4679299420635788317200852263052717697200259431712843609586068862901891570764427339762882082617622152492462079]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 132822214077938297761851819002498441500881231202562015426971026780384232822945931655965786580865520769395757481454994349205084171877278789648459367207912309796829559299756527523337003136590202458897589094860505105596822301238704873184055760253890596741727306273891841901787108768557261981068973969565841938731324106155470405736235461232773650539156172639400920435680820397694995186987154776733162693406737157036904266151928875420688022646042140977455982559408396946347454329162393125340893194875662355779412111452206988668931336635574804653107388891984838952290177206895650997360033137646615008568285146077279836811431090780315872417119171461578020189621975864055957059959512974117621907852714719277057753746536261991866428849405009736892111583026570545800567700678067063552315421152202106797051766821291625945933031192073680397457318459565864521302806277053428574038610940234993654806498600201686602174037183629317906962528487036007779893708117939631495584485145930968595216654539952950496258056388188979167556238505592611893994123691732625012139916278430550505759411096820903795391093489572528042253892154730537931806089327824140941835304454574403581134090877234484159557268297769481560953055066272421477427424826440693024226726215795668994221030675230830367602582039891499442026954123735747663331344108730404033460085113531656576456685302587914231822729677661327923541236584720288490147637897072626989357783696610357534749906458587417999329601006002171768107721888073164928372078534212700169721951570614876476360421046887039065627992908931541194191989989734547553972323153255033620505716122884842974945588471654949184680684604948565558757213877624399973266930804127721814793332225048530401012139192925682787936245165112856020934481498905961520159176827926587954212980264184662787187217460407677640051082779910314268622267631304109092763984031958595793247525907817893374156493229069432960710603621274216951900597377150451679214585717890335794591728160067345122863577570063285609311016470963422555218339860610829045340013773904931265360825246427236048982001147377012207207406277930418572673589542020666456476858923341206824026246344857736887251154625785117887911197381618219944417748062598447958084851741993777404227363501713128063046464344027678776197715743112902681200996115969585346042660531320344752101725189074872298269947979478673208227393437784651252353216473134282320680191063562743600371692622158798512449122970924143498687850081298015464097191446157924606246930420237174520630572689830540942967328104692242704729012545250931308824126159492824661155660248056132004909888099055175013898956782680420230552725586170979034115801093758248528544517939096871919371069519094039457472787506258672749851552917220430359781308340893530630781698751415754043707567136352432785681892102965927875360544782160119496331489650507691315457862358605375197997573575368558181264785455340155277748910460243808600239147283334266907172792801169547484325732477632336232994217246220388760655957664903358418317540670587353839881684267534701999149)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [455978178319485133394686477909628760960975170625864377493421039091520841494545,43162067047017856339699247370842130,8511596062154764362641530648129842479102552591412006806209422027722856887969909479876940783530006,2107401603209532744812589857960062555495721110667113095387092625051520671612707672666562139990519208383723734352504276358813297258519,5295943655263852732042014343026597688535344536878437574979819173096117808072958267699930970842663649522319921816216383514,314022468434725911711353567295993132627578927881542807568539810713050841597900309005580056766037691067689121093890076,27436395176856734131173229066918963590208123961606411303288897699395816996806844524410078862927917746574697036415590029439007,2297891170954205177217217212448,38332820853848377894452339757811661697702506020164420267650194571103866145374416360216018351594525451345757057063,69726994941177797659153945453806204583226534954367705393150757239021411410459326821668572260831703080,11182081281800627755508204528976327385402592020193398370345,131243555083042870226712770634576925931005384672942556290481045288266126807265992511578792253060132919,4679299420635788317193889130592243859582825420522440236511117222612524801293841013078168065868467935337623614,172635677713451532995078011318940884028933381492476021827955169982282124395367599936455650662634899760985278666058766540364427330,16588313339014498360107950405818627450799172726973873216249241351645391538402650760200409172783310,24578763327041956166453054885004854315083913524098546005944697728650356608146001310057796585048083305660821826254373873827041841866977500,16588313339014498360107950405818627452607100632397740257124657532090071935446146441885837361787130,16588313339014498360107950405818627450799172726968757692898749778912829765952640382832345297826162,16588313339014498360107950405818627450799172726968757692898749778263792658635786929266033256673748,41072944094869989555503030357958449772173641866719327241019849740070739332516692609202880783158314611445175230407301566411263]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1582774350474531931824266858849433244933481468076975160682800320513638469785160299245567014888097214113636111669757930624057933541895791890400270499043389322090913167185176646662305858346091651561518412079073786482000055440624882800943683283337309229670443014649340699847889852675391339123055326462241254804550526890402079520140668272630568612197953727415187472550906775125173448286571602113476435600098781944879647507635381770105912647235254273610283161997038627483141868547416932999247029899334230012563529639262867937143545757090435083670991183613828614715597901604037482735198140445391978076810698389162019963301263852141576605946820945860829098904650988742204936608653410040956263498690863108766223945702058205412813898367947111049971351638443956656629724426204957852923212429372782266378677207749828439787497853044029625128287955394379004683841148560628605047257769077450763696620843694189637402438816872159491517908605322103877909340172774390921771667207078176569098840470262196845618274835683221393781619300478706755917068055085970079580265943840422003328129635895486022638869546566155259557986285821895815181670132921012837371986047671913448974553927838296154038309322755248995239304751885162539057447500206623136345270828639175705091425354259176702544481928918776833500041028460751629860726869975491624355576960546679118130072917631683372558776038593926421330045493170922969116071586915462333272139882675102893366884586798894404981976732760984054832395364218365663667942459732273786004417278353273176148904895805267203496518111083444270216324425259884992462059089180762221563422375715741173614986623638182041816375882080803309218137025531030795628634865552951414363704879123155491760400908346133060908153926253543820094999215117720077200528911475993885255494143913383063963588273728693823927846732513718008443770864610722954260736908577459386760228712879149166006719322835995137034136084221647557761606541245708188677458377124496107624866025485479204394994060694869641164030412740641575329534327712720566431531782242150436648901076710450127677495085198260649583416379794680551685351130641093671345556791493545491862398961473064498803741708006913612694911301817145161487934908533911482102685697979895002478619320382048117997071661375441775244384900385287893506455101945982364845669952951713995228448762832122076591835205961618370980688585368723019153679529572342799312536480225541741466231030037055644730228576117564720064179485065131300230351816002082079229147982353828985054728247147803714048150903868153183889137197228707006068208852381685424755263462848218547596942178575533517863203186608033908609799612551538319650544106495732867809562232986577241349888007394952912948650570725123659130576204777421039575556223701268121974725462933193588047817725741828807409423522885863202281804628337341038346531135830)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6752631129017328609810821272930361131158358844155329544222173567204722877771250907771066597458041021910856255,138078713597989782368715464247755567286126763333029297637666589386075322653554966985243721386566988354,165507709651093318032273053469594235462,27436395176856734131173232621435023093795206034075179694321197255514551890814628854364990710836853759885150293270142539379357,8511596062155614295120454715221006882469988185561924739967942893627467855398947535321494450188958,324943386143256340729249817143370906533143132003432430091536221256104321144662183187374599811515810960990371631852155144486630053,5094413475984801353262741927591375553673678038296019831038291611146660218690425030415039209317001272789575342568402694823,523346227616718025415975518860910457673591495690431805257743089677443673417983093575551746926092891776122852133155496,4697656369090224592450999868856516990135981777052076479267201947882929918025820078442921288534224117866541737,38483200975587119861358592914965532822340531339144542230509169935485731982294860379831559030536498449638494417578,4679299420636255609192683970751382325706053547999368913348382502752380423701318468989543163406622205036049067,4697656369090224592450005222383697415084689136525530853556287904678197330708633533012252249121128288331346604,4697656369090224592450999565299659479659724096761422036850893026427197615746071193903765248915607876158993069,571203542558136666567694525807215932416911483377103688204078205309029274533250222760274770196915676099246,69726994941178792609183630680191993360559649970928989944520651895216024032486623864454671769545061040,4697656369090224592450005222383697415084689133231910341986322458189612568367317261348475920675391737027474097,571203542558136671044028805023360333324035415270600571740515125194518138100374421077923905854330963604146,571203542558136669054432302533037435306874478959108503916455566540967255814196997130531446357253895074483,571203542558136671043725248157708888399960353672700692384475175535295936641410617681167960982108508369588,4697656369090224592449507595590436452113138120685543869760005809238320243194702980837943872340512123434152629,571203542558136671043725248172184003928403471546391864318280169730358125576052904703169434407387397206710,591068576146892775304046935646161425983994403226246316299379020890742447088115305515055434397391693987032345157415607,571203542558136669054432302518562319778431361085417331982650572345905066879554710108529972931975006237368,69726994941178792305626778598574332909497634380409545319923728425755121777661209113979510887368733369,4679299420636255609190197233026544930671312515493139097018969690574359214810073431892229481943477302614667962,1075147203240287202844667272388191122157590693970698267300606592227641597767184345648772404745229693989563,571203542558136672038371720990853656528286624772126734219286425155991096483193135382356406925442045555388,4697656369090224592447518302644797306538502875237160868916418416808272710975372032541434794959750176302019261,4679299420636255580671693564343734295158889880210688919729695939160540266430926444012187801316092908467761854,4697656369090224592446523656171977732260205827196662944719403072333536156890060196976584915358436923180954303,571203542558136670546402011762397361773021223399571024217824018933010408135588927810009937394854021673664,4697656369090224592447518302644797305544516590047452029078397942480161669767590619947635368718882126583411393,21073691127132568980845642408906506227949062822127789960700896850632331897909255748766028520579620018017025764196023049237186,573444380992459056695132282247554108538168625785313073269806898151980153878162409071420534202187775062723,571203542558079628563707169263559205040457978803367032281276303414943815257146505520920176883951147791044,43385631293045317995883124306025108755483148104146113775790185980017645281006048718625111614030085234581602173795583393903307,571203542558079628563707169261748518015481618716044627160117281477432458670966552900798961929379494605517,529502791084904666620649706099929720905492352263532947280916383715056121030440173129677251991273631327913117283889893,4679299420635788317193889130592243859582825443561311991433352507736922161648445147330662444588625616259101415,69726994941171829658714954907212540169765459570603823599851929586300337342559467549338452009800545181,38332820853848377894452339757811661697702505844914893502018974955236280199832528603154015928768274640752288576415,571203542558136669054432302518562319751450021854636175043554584335474101063881369593186216084037750076320,204451309927573931147099142469843229212637916671628228758343421396326243553984989228391439630611429410843721297617314154559943590,69726994941171829658714954907212540169765459570603823599851929576993956470493868088058666464791606270,241812023679476802155688959]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 154460592778965377945061607123717829198474136237971721972182403078644236637229290527712436475922110090170058730862541031012674563205591108044195388016669409216802195565465344120577319745023535200705596252091587524864520793427263881954628324913329895594045390746380073343994294064486485311821827009642463383181192576618491140346772996781771593884347237499066837403565752971224114307134889297217042225525625553948845994950232623924262468099870161512747084329228233109153652828881236991979226656420740109283035337644324490191077888909867116944612404952739361093563647413904644346796875790213832246612840268461775115032358555408002338909045423863533777632770875485399669661710421802676682487937231787366522033617996000809230944731769446981563408978538042083309990720967427347896110811336143124757609710298523326220537354696867380751889495783895004868279671505216880809848778246663644543450618782499541404211344625212475174046110049659292642502314683969278183626556143823407044286141926093227097780285051713219755099333388736004884011344342368411963759397238516227380591294031424606897893299324929956927068351271219423911674023524361583329438189159331881235884190130145644763443179282797598483959433194426659058984934492122739435101830125447758453180626573685553621199988397000859976056996718865408324338648827941342323732637093694380324512307925019645809590392266494623265484690249934520976046111589769186887100797642558314046570924749166031212394449249964414053746487984253150100475786845936934802216420038971051811124092360612381944064086600103922170503151292267619582734990856655513921604871778473688181667958156652678745634766066237360999326915286326911205342369448944943349138235542330629815751686442437212132246271964534068296449544613465322212895737237635086227541398155240215466190403838708015497613790428061482373721276447868920581182658456673500842197847278041013021742540859649649834967944241793865754136061719331465628732703338267206465995691032791305551511224215487523911568088337747919218831797516637971684940601387127495383666005095091393823538831378324647084447236410987886735579957758411031886761668479775406123418860718825502710289211926727690777837797509773704489238897823593026418709515110746844976313127086422954748228580303636131081328141268587237668732919100192084975355050599735976890446959523219214539154312234606423076054957835618857712280982300356640728826923646092081103687662886932829368982957934716522745785323217518603761640420294851323914163969213191500084434449956143937926906494064639734957383079249994072873855559249551444215996606069005608643929633198934999612377852798692043566789279397639170322464905482235334088926254779764436578638429224908168198747307474117912380873885265335538141764624063284294473775808569268727387848051446389823109520026934594557499159591786488209888384182211755125139567523488413999457504285885235387085930375620146491409110987394699518141496795028428314569096535460173704)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [81961393041822683668119705459381733731494770976381456257955059,1039013191181001509110852404046245517876229577818569892642675780907183236933792932557658109262,360820133009094493633250073035625753020907086881457787946410856985922204449042930078304898318796623137656423122053075494433305935,23728945763620733150354675820055576366276523345,4679299420635788317193889130592243859582825441914602083453392891980463302683404999633948739714387532738311510,4475635838923537157155094327699097421423284079444984171874897094620504,4679299420635788317201349586289129294529439790318265464119298448762363479725170697970616327942165871533864281,350923655655844257118882007346565789018,7304660963160203570344417540370109449182835314690974308939056472549898214738678701745649176180264211791152697351659507666212314983862478418246519862843498673501,1621940833998862803970337786189391629105500863298093721371324741069065938807048832713237079376999394694433353743901410816416450946444923592881508,1039013191181001509110852404046245517876229577818569892642675780907183236933792932557658109285,204324179136504559455032296568011543317998445677436672442066932001009967289698264446347215954952881628928040879207895154293489720775642559848,38332820853848377894452339757811661697702506020164420267650194576220103146940914575125677941718111588389386040685,6752631129017328609810821455122275067972151758565730387892047978752268166153174102761620692433020595399144815,750424005429867559756647966011250451799878085567091510356163999090,4679299420635788317198365646870671479302204663362161285727016092231859497092283114426163929222465733101991284,591091122174044352557003698654946835424156146810781274620480418647024459617851087254742651344630661585030535933179254,2528899519987471962302267877391555149469081422052119914498109984203756716122522011037335860048292510519414193051867740359919327622520,2662071609910678327732938819750206595049985636723388162998677352992778852392246285074665534351436769709449931703242238674552775357821,314022468434737110982978640286497051757897031295259959698027778887210724695660611365338038463291425506555216256939424,314022468434737110982978583245013198113861711372123584287979638459222453418697083872123808275467632702366626326099392,6369132329542888365507201045508399325142826100939054388049049671935277850188921619336401226611789421704979324782941211010086722537806674496982201828,314022468434725911711353567295993132627578927881542807568539786181147739319731001356296836470680479411063166389564905,9191205214104102282552351578974863265757040262686613014846304878176354675581046808169298900539597505559487470485093227356557988469321248528188683775]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 6304496838152839705181488931416236374530155524186477683216053109612828588562862191562438653334575405289278496676618584418177382837828464522421235171781387130326212305592056411901759736728104211429584805506638731803879241577937870223664951086252287102404639138064924661951435965916217310621550736154569273691485183014292517556710413595648349349757161994037970640058126250825114748580691906781902730103302784293215562603064196716865706926710357683242815993125661141227884973753107737291083986733838851029052510761416978271721819457649588824260849763532951041569997928955241949664152536004538064565051504362670217428084876988938592201102238302369036736474638310652835487728449961714687423132160335488406881382237132948318504513201479053086707782701485886508199040051767815851892224576533566157485947481676810452180055507858700900582608921664533942936981251478942385473273191669644811089747961517285119124623151516510448636495598800473442892625577977487897149351050272573781913781425128732849212245442912671821502598427023024183641937928124078263897001776638567720999702067675362202728845734649181048758613864681548708537460092449011638338136361996395260261208049408653106705318290554522651477833108331604126624968239186990450517491319033255419206889314350072730771748609353709020833164588807764897816841625581648550528977243460153611574274152095702723701919315931703289868314845001661736548292670129628135104508855282710271522975563959674737363701469210833550902300782150023481247632766764549055919479337706520877898062888669910332049027271563899649148771086317357812847422711829537744144802698467383578504253068489442346787358982890689678542996589153305905471479036552616172074781123279673994549855066967332558430428360444026090054507454441361102398066586345752496653394113673568565800028511510910055069876259481127603886900810943523019676006969326497732246054399477762796743820339135623500558187629303387328890715706458468300959861347669190929633984093303176181694497980557606576552051216765391635257810223505903247511343859520495753098353520483754091428037006447128789044208379289880073396895452385571224711887190707884750807907696408637733230188840805030217860220296936024534054608885521645301078625048988926663962346404481541378247700969113990047352379584658118002877657248144219383092080915462317313018155498540565762510486976371491785715454090796403726282881560019160903950717739394575244936966860956698981251777706862610529524049509711578276143466181181498663766024236961520573036675405184341298428412267491987845888153277787243727270688278334706995252559229983726623725784327009728743784198281475068290789130759333791161625420512628177610648641077475072483323039226989019826804915624830244883504423803499370914907660516826388004982491841005481909075399912016433159770)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [38332820853848377894452339757872466452268338404943454255737393385543922245658131711658675039230381694369298232856,1075147203240287192897231017038454177226796111240745421131620723001485417104855531902575159638891893470746,334986226591506927531586819697562891804,96427464736826333174267346262362179921036926956856862073992736,101246415124550455868738919587236481847579268416709897796105763,16020941782598006619471774421671277945581304339945370919522305408971760009675032096307486375655008,573444380992459056695678657873493588825649914155447025982774403186504775899927075111085841900451458561651,38332820853848377894452339757811661697702505844914893502018989928320554654926944155053733400266299476807124104844,21073691127132568944145184790107789943780008279233230288654722525587781283321524876600065783293079643865661805989458744555171,20717421451266007369358591727458441586794169055487610241574850046210085347217351952598718061499175265545947502315809436607692390141114027,2572472061417274668739408423288775742485126577205598679601478732159241513877539687173194057485982525310943729193266034371,8511596062154764362628864783968754381172085129148967082862059228749594557370396802066036652357343,38944752137747086576724577092155116,91603609833566497628983662172048387901795482843475341013858055,69726994941171829658781651150613234298329436458010734202062640061292892357266246105524972708924864277,8511596062154764362628864784063135587070742885571076586876878600298969850025809547973957272057640,112398296289701139694197002673805824761414755884705270889151913675617173157831187725812745611786585237047687226838676021416044498222988769068,20716744867737370315180178451591608584906785098636284080717425813206676398240775604585226201910443449813007499088886782779377023348487982,26936109645076196025618161952798511,1841225312573934518293062096282326519965823151431034681935026396563279576630611399832792620614116514146993855366193624564222908282675,154208865999145605657357600560555243317,65688718254439203439143925700153792922112048333331932929528778669743151901546755526717506859030474168022977328953,299351711237810101996870310323865316227684427582519098,314022468434732631493494199118088414546502605056134733422762188757605048822910023140470160027163075913338229528573755,1023633074170197695057881344571172347789264828941564213166238295625590081839759054477705957593932999276349,26936277996459205673998927826138965,4679299420635788317193889130592243859582825441914602083453392891980468747201275566289517482730800352619247447,2662071610076708925363058020495898592840517402644454433372561689741798057542541179033065959526305437506009088913786162109529999914858,1580431701878755946094407624953704173203978832291641195,1414231471828594958295679068724763721965022261186363570814607095860014508748909883121877017825973951331422151723838010857880962578288,13630759780753479773091092093843314,1158556283561332707124631947391968505595943326496262078389376761258831376566246075453192167783958435298503212367048750773064744004264394248796022,2248326416552882041053756667767,49906512098199044214512884572842885875375703058635690644109401619415803747881365103674734679150229997126544373624,8511596062154764362656909284981673536307245612858473168971184447561262275381399940252991746062201,11585384217219849898358202930993264410337462416604609817667415136266215287296229410301895968989296816323087389690219934703423576640436098,324943386143256340729543418567036509261716076834479998145630558628340339721666962062801365010538441675538087194981798966445848480,4697656369090224555777885939043372270150926541857077090072457149606274681305075875527902909280708012374341561,69726994941178792305626765027090488366383597814890968670965978834393394858847862618328601907664369659,620620080794188634713256223870905132868474491660791971296595476902243265555674457680854269072392023083659063615141887]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 97808979559333134480189061550450685483190640411410777993241034535474651243220402518217505676589093662504197876129942297223853291464412923917800983670571338405516145787537916077111165515329688077360293765469412485166713309855816504649498605471443013459145005564166414123287435168663590125013965888444293651182550287645630964091925656444918293915378179516850625917660848484833912145595346638321079614451523281799789267293766953127695102044681826544524171477552561553718610088832076908049069977874572178352482062806076591935349493584111452573942915831619014052535533734857304627686335986351396142277231630135576893893419432953151718919891804991523776633798577258336618218045665613389946837258470932436774702787099087489586114811557954916821587338718789027905450609216507263674772172366319248527573040094147074910265459710881984618012021299100104013243898547187385015457498818735109592542875574833825976867821556200469817151660898896830937825756427054347825724516151391954923278363826322585458162181473650186278601797287450143964886294576102167154660779575565099482652148315455733964935376780039356814410400315867686343811737937563660890716522049111036480121676459082322956808872083584557873280823953442804545177601909212011968874836759238748231862085029463091308786745379064218070393106139713581375511335835220139297199434537171999545881950722678297976399100951633997293603863250809216646331373082012701188106838952207547599437409240251256401922137981028898614736490634481500291120489650159881352614210410769137713883298411275694954301876108600536876243795097053144364071544894902475583803114123551722126846441893497483853772904623173070196628439570979272969133259728954731109537966534664130580682088876267667108548990825437001163451730261190677192186364946934867790307337517073488954473179824639768378753072882973750995562520861931935825187121613621313182526576444213773299266838368901763244295197630209553355943878461684613164414318783841466954687600501263007587929878715800435734357830093005675182047330943433819542870882183357486925344633734080701563507807854626092639791558524505914818882062395508918687493324241684207068136811255184284421412746939038688627462638829447262674247812157691104345943035842010163107678417377307165236001835259842068607148759752507414477589812603782005573242293827823201240649535076907259175304471355683937161725903840178616452343384096047826656386805451176556781947185985467263271117737710583168373812786145528967461105971650494466456852517783347449554820630620175869221658644452643607804007420738794589302607115952482010331118972091928739036289349267097000992586596360923730536936080732477908442493753438293434809659319016849084206876725653144396075418651001951385923330729827126613268255376599999927612850652172550080825518479717762875067730118079322483332238860523201064152265162138962813186516942646624733361618647445627885092625799413699879375157753933139782801843555477584931362289152590249606239996374403857899622184138496271864595235213)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [571203542558136666567694459101926164296194703752948081104040379614793337107327825405331962316162670376981,4679299420636255572522553555412712918138307740846674151572871924381683400838545941722365020527536721988007970,8511596062155614295120454715221006880662060280132942175742035139314192864606453128473634666559526,4115774765669445286191148395910468162649601698772325200057276626916120541693494470647037782374949397660779919508055898154,69726994941178792305626765027090488366383597814849062303678751861261867946870571138525597714293569579,169496772971085568693976946232190580780,63885037550868899586911074079579492681890043846347781337815470737710735987874051701748343819246453132308645001263,8511596062154764362628864783968769191717486361467765934271409431571407137687021169093760971290677,27519027172955515206042214105287383308599830054965411682713897111759639349031610406950301799214330166714084161150739160348729,61480129946108494528426226167263016845484920992508263826971300254743560652860564524349191635237411510134738368574,39667958168844405351486814660379473171432950019165743964951289330993452353786598746017694772137627373140380988354656605419586,77751319079164982509333169751232274295281683099566666334634966163285988971881017652606446996134619533974641828084339883978701528600371028785667183327305,1496454774608204464511978438566686694120560096914635101026192076159050,21806581508387274287139351380220847542675155800299572067091992574895839599445717905372685648994981637217586054747479020892664345544210560,172635677713451532995078011318940884028933381492476021827954967751412913665549797166947525874173308867882926829051260119004854430,11389522891601454009329938427654419432244226346260212811240118705290536894240432478040519814964766643432805545840841482233295513434886156627321403559,103122694118714320901076507065259131022382601115525449694980686235115925137933350443432380708102292594832157410607905691454807128997045683488886341351725,1390305496600124962854388816754809119132002437082792456331167486030909760742217741227211675333794086855735383587474564740491040666992615446657330,571203542558079628563707169261748518015481621327466074640306749509333899253345312690271567941599072729454,7780118508980880647012468184033947890472630987772027078110469644616989309631304712335703664228301132697549206,34401432907372293315395946845878679,8511596062154764362628864783968754381172085087240407275559264970957369530343882791860123132344754,38332820853848377894489011379164533347749949414026315331623274941426345661036108798036876623582396697381292849606,4679299420635788317193889130607077007691431762354370145488099404443327574403565895910896064278346648445368776,21073691127130314086333394240625091396055990773618865668213249377906874916702263577648494904951640153986013905796478615534071,21807690576264922613086876984754008214877666589113899332147307165060907592497557679013408784777369836273064450427713285215299226015218170,21073691127130314086313233803581650882438156920468264383295307189821457512980027989331621923878150190046252307432000976959999]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 68776362866437416609696898495439949155131525829292627827111233605372457406892675942683477973960453708478732916707117666580616931643789006236715551832712945078814783329651184927691228192699346586532261004036623325818010226978705957842499024564862495927519530433029835659359269715021888455672264324135031173151439183471086367248240115978479225544753550940984805960804257257047954951829713636071703521494800218363388486596435799386384121169847116485473873504020757948935722529249157510581955916873269708079706487212038187807213030972674802000926104222300111926981966870804858818604059203630518824032024986281236677258332983552542635142260376989668634589605076925767356631601773219665210321418324188980918027129204297038945905911559375023338552546962538061943513660160899310305969060344322787419328597544868655046742941364598740983576900462603297264051861501288820368681703237586536928418070666446108360252898182428225380637945809466459118258596868986440571167026782669921923722630519916910389988407255653849109749357265527491030603660819112060556761227739151563624832819405077707594710892921341721798029765167143742579939508305984338327878875784036743366102481979387415778214864792040017113143049656890917180975937184299505978304538918595168980349766346850950806953053837636311964548603567347727361545674852634895545482821177582155078452068271319455173864620687138359484300383026523633119525766009256374774756534956838810900923348162282681627508651680950109962396809318421641097468138082503256596586324765686522649513870471176325174387297359309836030453045946378626244968976747151657737632593372030008191185866390508581269388540638274857470434953132760125964899220937155860139272969572498400159720045682694800952609028589840500339873961523726678006139259411109474019530407013213874189986633634926429545703921227786918664780302201637688385631546761226951980015936620637157351241349506652793267643417366008890249667229081604975375099040333337097339946849152910833880060307129580696761506617942528983800574344885573499069008599989626780857526504486151115468438822215653511177076358845225611663790801917705286874133676354726109670946495436705966375534786592311953888517261699324747007401089756064848770760405928778162024609917345174896287915432162504851728538858507461810572115531920910879128727545513977286692120069922739054145910569782557919063349672990159893342176402137339971707575877432887156518247700075636536277437418788737041992778709637082938188016159459264147070037082300023958883895903269963877119651285203334712597228233620638913947141805537430948629495390890008486074720969727034284161738703721909276554571844991994532713714896402301684289041903306736613442508019387070145836832899036571449874953657382337749807679829594608092511058812772747451842499337708504995283899314691793463870313363156912491119803584741907220)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [2572472061417274668741869414138804106621896948913100331663565434431330256471323872373075762910164973478702593715623541293,25441884249866228641188634792387207632427651645703479136670837022802563178439669676721452051036262858249216282321383438789954616623741504,2572472061417274668739408423321375779047886939905625027782767096602169925779021589233337919453369594347388067050720180864,2040909653822208547015715410606145131459201911047565787534931624348540183898744288962286102904638359136935002679038738766115303963300,3359256246698671289800074964024338782788065192256519940356824655911338395882345843574747642858343469007792404904351480562,2744206503623488160232896485666049922972428,38332820853848377894489011379164533347749949414026315331623274941425721158497464561734257277203214340700724378419,2572472061417366408686509016999272518832846603430256671633577571306091746561613418991249816178526112033697189701854804795,314022468434725911712021103989914642092029924252299174859625388633560733935212872077846665907573045497944385712667452,571203542558099998924745531403505167763040660062956181360974536207745154956081299974497597351166931483460,4679299420635788317193889130607077008574922697905658528268918460814956442782573039909889684472215309733968765,30411147036412852826456846038921606640192673255623312360832998004575156563481971125601793070470535657990928648030776784436114,453161404079390359319103450163030723284354057848578426492440743086223763867744319176634584088185740162976348670901179,30411147036412852826456846038921606640192612450876888711902878592860076723676876795013038548775378914278631983308128982776776,3712298222218365823542095463735547685084682985544944495177305840058907327641473246138985806362506128504784221104265870286,30411147036412852826456846038921606636711349796008382216801722882498755523071234351693011525599116205208759340265752441764852,3712298222218365823542095463735547685084682985544944495154267571003828404361320756164351232188372530295213505418453171191,571203542558099999920120505061282707556961545502424583891670709355082036692543980082749044328897104165887]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 10641702734541526660079594883969390279663928034207500196491063530420978046708251612811151056008689786226391859429631387432603959940847955079258100560760136772374174832236810483931381798541322404310458064464527379440773062144594476961441304117634098384842681862698294564330621380454898910085152604799363951040130030394634820436148760666945198537512261088743562163514742662847700129295077285168821615537141635561076658718714294850168345201980401146329046159379409006711253231255790593143015045895541949765449531854989063564396266106626405814770342144682183026140524610367697604676460869541436565533381155150352356765303192569745023657595620482669750950851585255162580804968440697868733080911981352342316868297805017068770197036824944539118718210389635791014516961255813789693615448668606374203818445111161301325546890452924256082720245162631186600877549067550507435055096002111755384277209712689848145173019213466275750083643249409896162082229443349579952395829831527433270809854130438077015637648091746041325539495663095607220229282754751225565573500934447875652877627542977682936438753265322059012621556219429436214762243517105228560845988228911461690324189378744925717562968194181471646279698574106863208124927049525081321612123820376536969284970720790376330538146378417073741683351097349503935465968650159608627374657876975353377695256902772084934812342720078754866177836200989023669578466569257457374519643870623557091144593501731979314904829021924791723663677133374789484083457616175539700213823093897819100726968848294684139290774874569476259317044463792372816830531455007190410715324340968672864308415252719902808175921212866409518754388902942433726365832230881224433192068003164223738359737229249513524409854761267280699008747337208141508042195553187190582013618829562055021353025639866967300013895189408303910795937314810647935611735726418020750061370051634190034574956563343666609522375139664393775699077877463845757450223947087445948080333418286060407196054999602437333421780767977104611952446104020286130330075417829408671210984228761472975634899593474442635919036923102142693422827322532954636031544208222768874243771127739149088361865756631215835016031056985740634201895951175401819024104553325569308498607572719705347727688350489007578631103576977029613118061052065389283334578017053707471868800054889190704978998369190964095405068874163845592313422581270273421582948621014695730396686873928261696722269428090883074957576106810357608614672021059939642298710245302274877148299094200795987644286968556085045648214772197686612875243688014623882219054243926819082785504895880048231951608038015811915575062914069795476675031084987353202141781160486996560717342339660457042140073667573588407501817070669645347134071129213437059275673199898111623486094855635720)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [314022468434725911711854266674354795332173481705377255138568381079278454061931016727920094518324438554148662992288911,7504898675062072085989529439957380611978235953362782022170358713534589421758592948752228503193668067841391785,314022468434725911711353567295993132627578927881542807568539786208087964376060867573274919816870136289693538485124325,100622044936080703285497731312194551560626965906175012482861007151187028458512780709051975538822987008,8511596062154764362628864783968754381172085087240407275559256329190495341488240770369395762511139,824295792116373121314797414909497766492504119297048834923271571799769306547012909700477488099098145963349,16822755854792287889438213799876411830801907063505222432602509490936054258372967930285908350942551,9247957623214526434814749970452000533147353650603663136092798727421910143307200379839637893704340625319640408,16855311718504612105556086944306096230218770897874484486416994809290157253596117327424608859700569,3208860277881356726794864147803,4679299420635788317193889130592243859582825420521837585695677481484442706900261707962058978137141601774976348,69726994941178792973434047971853626508666863376745048377193339774056877805873093581203622920036924765,18824324462786328761422470980058462,4199373111202884625542819265887,3644650234838350151290476477792,571203542558079628564617869420059728336113255654085124693934886348913120582066326493241416357799098695009,7798466497908801219105355722604918540269780739670362151563019709233103031211886512173360302094330414671969635,379282642461150710796080213303640519590753908957394462345157103701021646672598289939417145049524174958178849194622308,379282642461150710796080213303640519590753908957394462345157103701015434309379614301621133394014949516552718191279461,379282642461150710796080213303640519590753908957394462345157103701021646672598289939417135139957903249345217292254566,46299150691058436376474635413042055614105701777025691204242810510378574377098261378584358601695715020972014812519,379282642461150710796080213303640519590753908957394462345157103701015434666218768043076201793615041537568546182249832,72302214167530318042540963699290234917009345175360538578257373538277433124897330113278775382632451441165311524201,38332820853848377894452339757811661697702505844914893502018974955236280199821230002801804624259765025275860073834,36997581385003233618570839171808619,592299738460408365404495574624585604440142365921974586917740279186914881443479660856340657789744037625592417857158510,1104513790623116273063050930170096794651370762398711151,5659072544369824252462378510663698026422024090410494836380248976383665716087841554574056340615036304858858620727456808305,3359256246698671289800074964024338782788065192256519980800036268525346600223585254754675512599405537928965336307391905138,21073691127130314086313233803581650882438157016812710603821715513718838594088017683228773818924441755945328975147959211638131,204451309927573929042768218412321993603499787940937077817856177126702074142347601764950562625750264906682710497770647595706858868,3349169333112394303121731830201150104927860479382707732215150801536085904417884935557220469506193077044975457047396072821,5296097569951821044419326697512830658628313977556898654271262937013872712774217017045807526691313502745286123810107538806,11182081278511535355100544698736375476145783909409342537079,13993059674162261238032778980912827731797205770040194005095169197714020399266008661361235652025519265228028643392392669203153562818952568,172635677713451532995078011318940884028933381492476021827954967756349427337513413467026003152584710855886493130351319683189292409,15253321441563929543759820664678932144266742506106994908956713603423492459260636914907387294498170,5229161496000262736144474488187,8825953877872353248150404658384522597377862011341524483709517161279251661786669089376268258308676820792360316,75912676393759270806055395716300242448950976704001722202226513589123404521666104990349897032814540740136955657597,94907467507465010367350398410696822049484491682928151528351903513891144277976336847270802619136632895294134386565531399103049894396445179267,2572472061417274668739408423288775742485126577205598679601476923986055980237375391290694581636273934700725141938597117322,4475589766603933667508589373684899433298688089685364254024590394768781,1414231471828594958295679068724763721965022261186363570814607095725214775413156678160404358836832487125242485076968036324311193206160,21073691127130314086313233803581650882438156920468264383295284149944949399460663163010568035946513458679357565291884015893914,141425327583170496475174798265621155468254800597688241990890717927103439522246835382469747043940238662115929439737722410392800221590722821531,3288119871729151351594240884125,41649633117192703480604705166796938206242643211076526511632563188008496814110545427933200179840030110727087256365608556674462,875475120368854728812524486677022860326664030101299977468571139492,8511596062154764362628864783968754381172085087240407275559264970957369530345653679291199249300914,571203542558136666567694525807215932389930144146322489354960908358464506240273997246094353609666192326071,58419441230665100154095432448034285673058380697964635649709216392915566010,21073691127130314086313233803581650882438156920468264383295292379275541305283699811732510660919563032107440475314799811607999,68694852760389710037628730341925545834798734615106372882393553027700258697672773393809511023676811580010431364546,924874018844367430270756253357893356799993774775780403674196953983760244317819949032912567747,571203542558079628564253619002767183104184877986974757895819582379248224999551238916980373226339499621849,314022468434755028940915969007076304795289359591385787862660471186854253027999653518704310079853046852258503298498045,464420176221159335787661888178837314611612180698022588575194985098945732182360542656823643124374103917494117210882415430180830459462431504181731434467361644578666036735]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 199405593547762815743210862491434937807321155929945213889567728303894324113331584120998578929095988262843173777535206390408117499094362427283906745064808519222763254567962130353946636743365025118973192128861177269680856733219517228858643043017973903472376956894435947614113950342816765258337179548278199680205893245134848352454554573042283505906847700779093664446476431821396217326460547550960637519677125071617246647716014472937565477936196588269737049410705270131990857227580946444766715452921522480016797870341472089608226409906994871036598724718957808854714815833181335771103597554072627240427407570005427218488781880085999874320580541440457438011978772013166615321316712046685412061001705734896301524135381458825879440434302178248842418728015331826528732866959046622491867721929590856475736405423940385145413073150388887015449695450721676935430867061402413361380584672865596752811943418244766569120500467889335801426564709586368181987840685509996211039201766676324109393539218849509537612788663810507586710947229289910952580188855795959141551206882109448358068162785545647847650619344977278852254072897518554783202617116515649147274447727153503382515471854567233375776413812900771519741407062337712641554509616009403096626965050656859845153872439497687286443470834036793215335050628555131457960612189955054149201465446850515675812318633070253787054900960155597419134636412566327492795873720549990620552781350306432122462118061841692820540876001180516873481812404633444095411539741997826920093639838540471254929486767302762005484702110373929837834182385485844456930093953322614704737957077838703323115743558593887721478558447274533648808119847272725167286968740688489646702379749776606039574697113265633537573372415569892551364064604837493125966188721567223474780904585197667889178296490628562137572231809949449320396964912281408799877891975901950022595009233420903802060730040381252915391906117227082902404537537243928639158928727454715654328912143965178911695650707858090359090330827908689502775796072220360272311155424554423072361690225666806019024513319724444920013401708660078418179861102277525216501994532096748264537630058528471249752468602988977320889830299452103629637719582741958999378328384998956736583489880708201808318231736548584858809091027427288020577330509590108790216470786655170952250856173318891751052952067413004679081093424596467805117076988752012526553496826697637919403620399787500635925165342219978597318304404747087221912279309839138609002356566340698417231938870693954599080869668535305743904712765219488689972978198569133324727142825429512780617093098343010973745285013714656651378052593581834705619357078568845390896695685318866682448259827139157377807554679002559958133671514315354404626914382685386453318739904464941342096793692300655395102316215065191664406749395883236264597086480423360560787887403638039314865241829416307206685145764765343770098922177295321481836226733432788585461657782692352358455461013136070685430580740179189828384879689032991241245517438765569775354418818280867231827229788310818266766)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [8511596062154764362628864783968754381172085087240407275559264970957369530342849702134401359527862,8511596062154764362628864783968754381172085087240407275559264970957369530345653679291199249301432,38332820853851932410646308110980959369964848826800382079933900063136519242674600769355290216986458811058616385479,69726994941178294982390355240448332984135450994008961847527954522186194357068025625536791042439888888,1536643421109739009153045646044386339484872374553243399497651207169074417655694924291438891724454293947633137207957137746027412671153007033958399]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 13194986360847445638835945956728601772644617943502619295970021734416245087907717220472989418019865832374497822965684698840316017283601411389960291996733253268117908288821482899627615618011219338739793375427534759675200414913330862092691767829931343434701980985736793958448064294232022403169624276963145765719997199108136000881066123369358512632692160188359299314694391169615503562320492606001906027651151814048541981626237319134762099289342982590740298356562232839442452539975895011580722392623915896040924255858517657511109758023119839722492886011158938236798381607275404101087006040220237492182149628561882727171315179633929493182597114280271355137528870672943619487408269542068921081282456014105281532447688264479227130819767435748052817570213976483766059484030378649815231273156252896949632282708257135566939960740856441642160321605334685416305069336367406270033761286249779715322946535835347036287936859547985752566097885476517846438575500174970413245274271589353759271352532604385288535554873308315795119245242168272940289650471668577107720355638705131264869963989246016038412361032180049710724063056629724568316938573750082453753067125661004955902252175255461838361647880953854840530739327539620504379777468507828475534121807824047215856156561830181567451248529517353857496181853428360086401782958590702630550736253209623470373370893402081678222977570663401274641488706490889120039793153073646560495049617766073443154488923930204951509580913401876714346660335472087921770367468930027809295910129332608259397524716065323755641142652883813291492970107865873993210323347064902569500081323096668968457280892296594958009586263159249596665779377331959196752445393300727370679751099876865624163066335312769973739000651796945598040059114912283837804141021083153325682643380637640744204880237715492898724305075920274393397093770910266601837124092084579650548429149422812670451715538655323664773797201863753302515768352578259937209480740107857729572691612117041714770462081651379877183103888881884660285377777052671791750775124477608837155565287288177480812072865469136679217329849326542599889025569859112072586762911198305399160506547102556239261122612420692035875464680789914307115882024536492849009861936582861831904029609872016831324193743011405558987285906254544212902673817137335208101900421425320516430206371905044306723617676687220262971468903492313435171168495141034808458843530419917746280871884035476806096417532941241737971353797487622275340991971030812718823004436971660121082340998031216298667334903996072103506570409130862436880052076400356659602467314816315485940766384942998478636081369775218355105482159386659079062631944049348298460947339392600080227131681930837398391402325896552493195650244178942178218663443512276913400537747364857519156)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1039013191181001509109968845699310837545420542876026278754793087275069522746929864491336319004,72302214167530317875666964580693550717046991829119566161529258584395195455522810573207443072537802929318068863005,38332820853848377894513455810880554593289568975500095065421329261696546348258313212091302646658859417439903531039,939058338617239503355613392172137552108607157601642706987466462300533115388414317332956493777785571691053326259649686968162469042479697716428838,69726994941171829658655660310272143738576314697806080075582645093897952713681800314570575146727358507,172635677713451532995078011318941151047684227351683333732773821384264637352323436286311994159246323689002437038469122780068692017,23852262838664494285503156664847150627543659092399830839306702463024904518153502493261258053962280262378515420563039962469130654468653207,4679299420635788317198365646870668764983401397569234963359289985402331029871025359944503141577888348321726940,4679299420635788317198365646870668764983401397569234963359289985402331035854336242570782363596897000972468713,8511596062154764362628864783968754381172085129146774562786229460717407333285797301011217970741741,4679299420636222197725116744742934478142551073886900936964793455128453729487977003251350903141911764567966191,1039013191181001509112729679052572551226411831413109243565742482547613582076797139146531521008,8511596062155128627897398282953277016993282305835264138258179858747154902296512809250193148068337,8511596062154764362644244525221342077432792536378263452400224616857042522870688131997419247354354,68544546035092184877925947364788188811856429480908581756747149049832565613976598459075623161522211137282000404979,8511596062154764362644244525221342077432792536373147929049733042988457838689584267002126247510517,1039013191181001509112729679052572551226411831413109243565742482547613582076797139146531521014,8511596062154764362651483849920261406764364318400352820525744410609251972413127508807165809902071,1039013191181001509112729679052572551226411831413109243565742482547613582076797139146531521016,16020941782598006619471772765117340170357829338217771800881566850699029739561064249105266868601337,131243555083042870226712789633483548307517568848157967971256000611170476487745870387818471158395814394,63734730825571374427208291101106447039496888176822930793704884290673288382065009112874953105354348108649540469243,7780118508980880667383824597303033085876044536019708862142314967553758003510436150741151443144340399796109820,131243555083042870226712776966956806096734821899480798953101006013968413209484338419415417685809414653,69726994941171829658655660310272143738576314697806080075582645093898033892847486866116658844812820991]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 924800200368756237026275074691314859424821167106005265818346856924301686211796426671187049849685511926642470313843381072661767810662563987383776626181749501323569769599049139798172281228670876179979215233473774047350854843009947758534706370504701464271648088895585383705866889221788814620744390321249875464048448414293678860601774863765728470612705834727797529201945460904159574964632227185117693214860301410098068846361485017044471857484335813310111618568872692533495969021699262088809288918945435947715649058453070657729147682762205109385245031774955178598245305840132201181765745444629166193324963847980318608745400633249284438199445923463295185291570907226558551763127892780541706714006375413758801788594853944098774667073174741801499686060505036803570066602878668437600422294733727699595290885837644571784003437451536739169047964057968721645226433121637877105259148907920873940421421867995811330499348849158373751102164005602351489594887905346142772137348541451694437391754389809244625902965694338306435906558333390955107444372064838008288329133097637905706041800274269544834365073536980344899582666615678925689566515931947022722140943932307627418799107397751882069351538696369303797377859694040776223049984212756556987485974745341886453506762333079183334186683102839780307437748709968051789141363939675086031914373896156761275352963122625926445568590981543057067338292181641327124920984315586316954830552967751498972135460469848306974879981931196895669340723034136390353581114005620004511716296140483289661768124725730461318469935594547310538368440273022951860779171299025263269967053279765792634149203749170515055445031765711492584456565370330528878636358061032139630741376035746824730594720276774457932987964184533954701754804493752793141328776332872734638265165252509716729999005957407920887438099454637836015580174866411553515892797248998214321110680663945403200168887984902174108708599846573832811718010458391574334999211873432122942037382260516066609282844284976889795818230795035111096357028513618022987255712323331632435957178989499721330842218960130367142772380044604090425293638908522406292042590037410849772476911864831230581470922702407796411220383543504560030578528181698131537611901801081554357363239187976985685733611823422898230017481554874332971036974530768774110254747043633863521266396532186271731147558650717420303338990256887988408952129101889105237109644641962090160922410455113837631519872415387610157689631994023138797775364578989987854333344314003240188773724062174962160436360992225799544614575508548154307256794779602076389466606133890391443490965326395920248894197222865987838396313388277940277640576516966592474122111945991816159026383018810229875149208939183811270554038303515702486383453713776323025605137947884169383131656338793901468369056600670235425114872502864369782705502463679040537628336)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [5457542365090772873681738529451309716048560101520680874176757352265880532763777216780826866497521045383234530391430906368,991017909346101326233750582412714952933889,127616273308297364616019966694464733698,523346227616718026783074040715330716828583663371211894102176776387015775103933953775058478228181703891900729709937162,7486550686134151493526283109450103053767285221367727341069959836977399872072849222004909208245561884711961100,4842280049907764325132667805222103658075736540617446807320807460863988224787066943402870819281935213890194655350098084366,571203542558079628564678577822941561446296524872755535320321810021742695782525350534200874756644463034902,1039013191181001509109968845699310837545420547991549629246365900966480387363988928344216421164,1496454774608204464511978438566686694120649229806684705997785888047920,14385576708221059837638084271331276832615133688288459523890863119710142762010261327993936520790834,8511596062154764362628864783968754381172085087240407275559256329271674521685739488933738319037235,379282642461150710796080213303640519590758432638046998901258604225764090685413337322629937125870940034893258736911159,38332820853848377894452339757811661697702505844914893502018974955236280199832529252270357455421565899397476238280,1841225312573934518293062096282326519965823151431034681935026396495846796858285241228238705888567766837314555413232487041700720657357,224763328824953721676819060920052789842196198212869593583562339352008065017605077425979369076671051178860508481338061389536805887]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 3341304709742589579450316916780080247465554401339774136139000284117985890286461505083873890399092723356791558874520090332993529037968398815857678822715586226594337248371939399130194076557459456357443030905933262937476332754635302979497748132946812817755881997926132528052456247329417128526737488703599828234941493748715152212705343225457396494170549957652233700569428068652322176530938520624464210729822224627885956303266021675850419397147763053013637718424571133738509445705234571459182031891862969154773548463274362345587930339081106622390779424830376030920600097906565711592372678466796473871843616786590163986709489260838525613501233855125157854550900121400097810132954785596161188801761004335887316051614831244682377508077627816851440290679304075574221021518544238268118346106528614144339325578454146979622129236593269554719331038965478481779293041660281125478361516033640976801139160271837417542930951221183793513094604466536022270709195649333420237859674023791615015066046231148478782901450516882199789661006877868143386352198075873014462507730417052923739087359206662967548853695521127622921824319190074563253518923676882540648297542067792798557555044613397426244459789305198064831230387226107089931494224445686262825522349018710214467478032644872224879789903689218656404843444908897109197982260962570612659287656850595934362137264493035258316976803973737837031674708666533892248506584489575193788318539410402772656661888020704881909885102719457463074500909574999134996537393481004518335471001962298495380003776837336991699515997021800648538060428515799199029101343348736767437602232642774060751760678759514025421628860566166956363888256027014287140460373421688235078215578420937926115501503325093630314142046511720264750853507877587824923145195336192100449159807003506443269870490453773517308198943530751163233785167201267685597967995044931190800787082583703567270474859115678526067909577419625667589309815209951212235008950969486431299007640541473166137327090055182198235340125210195011203853151995345628112154461900670005079003388862367969986545493705576238374130513391671800183893300823795759789011131483507141362729901108666804914148054663875154427652123612344626988864538046941570493683253582230823816944471752632116227140350608046717618217130715383332652225325815656891289499108227145606381070397721072264523474707257873774826965087761800451919654882182061908730689949448659493637110442315342546500157702249973310322118634772721666548292887802739012674604675148717771220524418061343459763342103805200863108008939845597365032354089735630842161243594183897104513740225362009365477909142398691569372062228285810183570298711665663256788453306592056938040311179934327770266992106479591930433399707896484741400191670511124737560989006236786070735922618696940926096382921811377177909188553077488288150749578471967199582226055246023487288059233366424675612778684010812855702)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [126832664939087098280025493859779154973806218612796176605809574264146318033681862648513909]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 374 s26 17408 (Replay.Compact.unpack 374 17408 910151773994066496598403431650080117074367832915098729750542669419308230290081864920149014676285548655770951970829533596664886944201303682991821205215695732726862765673434117919017147007124784259731980679846384306635648179008418055279343615606260890865832917841196050848889775693827026347020195890180564918964703133767722097448157788272651915116340724633338061873461761491078676250627954499344817827781814377513648514557120058154761996183208877346037481675686112072902983487094684219767802873946824184271280745674700497709699731565318530960954650632015034689605693824138940566749916396450043582290237823454069023923226634495778555663714107331130306238090573356112058170449013705840098758325143776916089705043844494548352249472169839357168612092859348380608732050223744009769612320300516535866496138622275957925147644246251761410725639348401489802958414252822220192141395189111173835639353527198726548666135664692397785294959118439896315581674195680883168338776428392341903992826282785770166957733360369592758342336160178879667273438699132939682808241103026608275575235149890942730629657904392870902372013817429829805097906947735592490966790008330178706344065082640959566495735208474154000797897529234169377803351746131050124029193024345617248455981806202571131308713675260619066873863456399708804038337305842326787982770429623823196903605705460018412108724156860200408804235671284789873355229282685684478644507721249206956241260613047791885669480920247097668826715376691167166207031876301449265885057958279415050551992162280960953564445761426190959468278182308360313847687970238478754010170125358046982917372894661912802093078684050528173725879956165651515511671805202679778432931822177248904983514245955627815610556816697141357096965371182900616454117322876917033332059204216421620829406768273967655799938015869753606516922894091971914668550364361187380824357316308104734436548533174551551429671182892921302250283834005264115891231140544353935096282610949651694972660367689344776540137352332124)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228273308375744606125079191485178370259028495680557321967370248 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))) 17781
  rw [show get s27 17781 = 62419173374090228273308375744606125079191485178370259028495680557321967370248 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228273308375744606125079191485178370259028495680557321967370248)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b96 : f 96 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228273308375744606125079191485178370259028495680557321967370248 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228273308375744606125079191485178370259028495680557321967370248 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=77 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=182 ∨ z.val=192 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b60,b61,b62,b65,b76,b77,b80,b86,b91,b96,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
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
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b96 : total t p u 96 = false := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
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
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b49 b60 b61 b62 b65 b76 b77 b80 b86 b91 b96 b112 b113 b124 b125 b127

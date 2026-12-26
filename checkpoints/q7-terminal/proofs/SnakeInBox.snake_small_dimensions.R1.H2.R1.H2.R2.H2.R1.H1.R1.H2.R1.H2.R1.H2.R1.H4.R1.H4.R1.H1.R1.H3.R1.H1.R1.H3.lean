import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72020360470531) (leaf 72022507954179)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 11545744547843)))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4342021)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4342023))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 40134925950981) (leaf 40134926016521)) (.fork (leaf 653673445696395303623195672580) (.fork (leaf 44535120011273) (leaf 57729259741193)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (leaf 18143082831885)) (.fork (leaf 79716807745551) (.fork (leaf 44532435656717) (leaf 44532435656713)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 79716807745545) (leaf 79720029102097)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 64327134912533) (leaf 4227349)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342037) (leaf 47832446984199)) (.fork (leaf 688339999733990172990170652690) (leaf 65426780774423))) (.fork (.fork (leaf 4210967) (leaf 85214231765019)) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))) (.fork (.fork (leaf 15944730714125) (leaf 18144022454287)) (.fork (leaf 34636831121435) (.fork (leaf 17044242358287) (leaf 35736342749201)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 713101823203226734181090525200)) (.fork (leaf 713101823203226734181224742928) (leaf 713101823203226734181224775704))) (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4342049)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 30239724199943)) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))) (.fork (.fork (leaf 34638307647527) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (leaf 4374827))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4309293)) (.fork (leaf 4374829) (leaf 34637770743847))) (.fork (.fork (leaf 25841409253391) (leaf 61026049810447)) (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 61026049777679))))) (.fork (.fork (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (.fork (leaf 4210991) (leaf 4292911)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 4374831)) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 63225610018867) (leaf 98414008639539)))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4210995) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 57, 89] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (leaf 4227381))) (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 34638307680295) (leaf 100609542250547))))) (.fork (.fork (.fork (leaf 100609005346855) (leaf 100613300346931)) (.fork (leaf 100609542250535) (.fork (leaf 35738356228151) (leaf 35737953558581)))) (.fork (.fork (leaf 31339772813353) (leaf 35737953558569)) (.fork (leaf 35737953542185) (.fork (leaf 34638576115739) (leaf 67624193450011)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 59, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 34638576148527)) (.fork (leaf 34638307647519) (.fork (leaf 787387293610796814962434359326) (leaf 4358463)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 56630151028807)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 44535523123271) (leaf 48934106505287))) (.fork (.fork (leaf 57729259987013) (leaf 57729259986953)) (.fork (leaf 57729796874309) (.fork (leaf 44535120437257) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 62129454063689) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391241) (leaf 58829979639883)) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))) (.fork (.fork (leaf 4292939) (leaf 61028197523471)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 62129856716879) (leaf 4211023)))) (.fork (.fork (leaf 4292943) (leaf 62127843434569)) (.fork (leaf 44535523123217) (.fork (leaf 62127843434513) (leaf 62127843385361)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [39, 45, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 50033618231379) (leaf 63227757764691)) (.fork (leaf 48934106603603) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557165278745624596)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588)) (.fork (leaf 4342101) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))))) (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 48934106603593)))) (.fork (.fork (leaf 851768033450251791294591041560) (leaf 4342105)) (.fork (leaf 52232909840411) (.fork (leaf 67626072629275) (leaf 68725718605909)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 861672761804897222335639683100)) (.fork (leaf 4342109) (leaf 4366867))) (.fork (.fork (leaf 124801482793059) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 881482221023039860632889884708) (leaf 4243813)))) (.fork (.fork (leaf 4391269) (leaf 61029942616163)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365607)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 57731273269289) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (.fork (leaf 67627415068771) (leaf 61030076801099))))) (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 62129856929871) (leaf 62129856929839)))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 62129856700463) (.fork (leaf 61030076637231) (leaf 61029808201775)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 906244044492244896076461097006) (leaf 906244044492249402425136169006)) (.fork (leaf 4211055) (leaf 4292975))) (.fork (.fork (leaf 70926084202601) (leaf 70926084202577)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))))) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 65428660183123)) (.fork (leaf 65428660183091) (leaf 67627683438643))) (.fork (.fork (leaf 68727329415221) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 4301323))))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70927023841403)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889607285) (leaf 70926889607277)) (.fork (leaf 70926889607261) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70926889525313)) (.fork (leaf 950815326183454877938036244544) (.fork (leaf 4358529) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4407687)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 84122371432581)) (.fork (leaf 110511187435657) (leaf 970605443289473469417939566600))) (.fork (.fork (leaf 88520954880137) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998)) (.fork (leaf 131405532487823) (leaf 4407695))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4505999) (.fork (leaf 79724190703633) (leaf 990414902064898750246514917392))))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117108525670533) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)))) (.fork (.fork (leaf 4473237) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 101717107744919)) (.fork (leaf 119311441272983) (leaf 4407703))) (.fork (.fork (leaf 84122774184073) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))))) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 123709622067353) (.fork (leaf 4424089) (leaf 4473241)))) (.fork (.fork (leaf 4538777) (leaf 4571545)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 121506840682651) (leaf 121506572230805)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 4571549))))) (.fork (.fork (.fork (leaf 88521357615247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 123705863954585)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123705863938201)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 106113677861009) (leaf 123705863905425))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 124805778268291) (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4571559) (.fork (leaf 102816082665643) (leaf 129204361732267)))) (.fork (.fork (leaf 97318390292525) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4506031) (.fork (leaf 106114751783085) (leaf 97318524526737)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 102816619602099) (leaf 102816619585587)) (.fork (leaf 134702322573461) (.fork (leaf 134702322573365) (leaf 134702591025205))))) (.fork (.fork (.fork (leaf 134702322327605) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (.fork (leaf 4440501) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203714614)) (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 4407735)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (.fork (leaf 136901614297241) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 106115557187757) (leaf 103916399665325)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 106115691405495) (.fork (leaf 140200686117051) (leaf 106115691372719)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 140200551866551) (leaf 140200551866543)) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223))))) (.fork (.fork (.fork (leaf 1104300550529394713165380698174) (leaf 141304358510783)) (.fork (leaf 4407743) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 87, 79, 31] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747289221)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 121510330736837) (leaf 4424133)))) (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 1124119076801860423673539772486) (.fork (leaf 1124119076506712518494186946630) (leaf 4407751)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4538827) (leaf 4587979))))) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 131406606491851) (leaf 131405532717199))) (.fork (.fork (leaf 131406606491847) (leaf 131406606491791)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353681))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 117112149942421))))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 135804653068375) (leaf 1163737994057491022556762914902)))) (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 4407767)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930329)) (.fork (leaf 122610379350171) (.fork (leaf 121510733373595) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 138003407790235)) (.fork (leaf 123709890978005) (.fork (leaf 123709890977997) (leaf 121510733455565)))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 1178595087880760525202285363292) (leaf 4424157)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025195735) (leaf 123710025195727)) (.fork (leaf 140202833862875) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 141304358772959))))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (leaf 133606166782051))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 131407277777123) (.fork (leaf 131407143526567) (leaf 127008828350631)))) (.fork (.fork (leaf 136905372803303) (leaf 136905372803301)) (.fork (leaf 136905372803273) (.fork (leaf 1208304440340565946931072008296) (leaf 1208302022488926717672722595944)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4473321)) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (.fork (leaf 138004481728715) (leaf 129207851638955)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 140203773255855)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358904047) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 138005152948451) (leaf 138005018599635)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104933028021)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (leaf 4473333))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310192311) (leaf 141304358969591)))) (.fork (.fork (leaf 136905775554793) (leaf 136905775456441)) (.fork (leaf 136905775325369) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 108, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4588025) (leaf 140204713140467)) (.fork (leaf 140204713140459) (.fork (leaf 140204578857179) (leaf 140204578857147)))) (.fork (.fork (leaf 140204578857083) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 141304358756543)) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (.fork (leaf 140204578824415) (leaf 140204310388959)) (.fork (leaf 140204310257855) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 4555263)))) (.fork (.fork (leaf 4588031) (leaf 141304359002353)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304358969537)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 111, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141304358772929) (leaf 141304224751841))) (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1089541))))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1368103)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1531963))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1908841)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 32 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385))) (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2072701) (leaf 2089087))))) (.fork (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 99515533533201) (.fork (leaf 100615045177361) (leaf 137998441078801)))) (.fork (.fork (leaf 117110001541171) (leaf 100617461096501)) (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 26 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 41 (by decide)),(uniqueC h sub rfl (by decide) 25 26 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214255627)))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138755) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 13825064971) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 19 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 1 32 0 (by decide)),⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 11275493416)) (.fork (leaf 11678146606) (.fork (leaf 12215017526) (leaf 12886106176)))) (.fork (.fork (leaf 13691412556) (leaf 16107331696)) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 59 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 8 1 59 0 (by decide)),⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16644333688)))) (.fork (.fork (leaf 95668786282536) (leaf 100066832859176)) (.fork (leaf 105564391079976) (.fork (leaf 11274838056) (leaf 13087604776)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 1 32 0 (by decide)),⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩,⟨(jointC h 19 0 31 0 (by decide)),⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 131953073193006)))) (.fork (.fork (leaf 136351119769646) (leaf 105565330604086)) (.fork (leaf 12214362166) (.fork (leaf 112162400469046) (leaf 113261912113206)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 37 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩,⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 55 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 0 (by decide)),⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 12885450816))) (.fork (.fork (leaf 13087801408) (leaf 112163071557696)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))))) (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (.fork (leaf 16107044931) (leaf 16107724912)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 37 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 32 0 37 0 (by decide)),⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 113263388508236)) (.fork (leaf 131955086458956) (leaf 136353133035596))) (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 136353267253326) (.fork (leaf 136353669906516) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 136355548954736) (leaf 2236427)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2482187)))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 59 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 38 0 59 0 (by decide)),⟨(jointC h 41 0 59 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 55 0 59 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022859) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3350667))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3940491))))) (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 19932512272) (leaf 20200947728)))) (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 21543125008) (.fork (leaf 22482649104) (leaf 22885302288)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 38 0 (by decide)),(endpointC h 7 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23019520016) (leaf 24764350480)) (.fork (leaf 25569656848) (leaf 27448705040))) (.fork (.fork (leaf 29461970960) (leaf 30133059600)) (.fork (leaf 30938365968) (.fork (leaf 32280543248) (leaf 33354285072))))) (.fork (.fork (.fork (leaf 33891155984) (leaf 34293809168)) (.fork (leaf 2433171) (.fork (leaf 3350675) (leaf 4071571)))) (.fork (.fork (leaf 4137107) (leaf 2236451)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2482211)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 42 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 62 1 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2482339) (leaf 2531363)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (leaf 2695331) (leaf 3022883)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3350691))))) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940387)))) (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 18322096168) (leaf 19932708904)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335362088) (leaf 21543321640)) (.fork (leaf 22080192552) (leaf 22482845736))) (.fork (.fork (leaf 22885498920) (leaf 23019716648)) (.fork (leaf 24764547112) (.fork (leaf 25569853480) (leaf 26912030760))))) (.fork (.fork (.fork (leaf 27448901672) (leaf 30133256232)) (.fork (leaf 30938562600) (.fork (leaf 31072780328) (leaf 32280739880)))) (.fork (.fork (leaf 33354481704) (leaf 33891352616)) (.fork (leaf 34294005800) (.fork (leaf 18322145326) (leaf 19932758062)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 22 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩,⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 41 0 (by decide)),(endpointC h 19 0 42 0 (by decide))⟩,⟨(endpointC h 19 0 55 0 (by decide)),⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 11 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩,⟨(endpointC h 19 0 37 1 (by decide)),⟨(endpointC h 19 0 38 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 59 1 (by decide))⟩,⟨(endpointC h 19 0 62 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738064430) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 24764596270))) (.fork (.fork (leaf 26912079918) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33354530862))))) (.fork (.fork (.fork (leaf 33891401774) (leaf 18322210870)) (.fork (leaf 19932823606) (.fork (leaf 21543436342) (leaf 22080307254)))) (.fork (.fork (leaf 24764661814) (leaf 26912145462)) (.fork (leaf 30133370934) (.fork (leaf 30938677302) (leaf 32280854582)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354596406) (leaf 17516986432)) (.fork (leaf 18322292800) (leaf 19932905536))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22483042368) (.fork (leaf 24764743744) (leaf 25570050112))))) (.fork (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 28925493312) (.fork (leaf 29462364224) (leaf 30133452864)))) (.fork (.fork (leaf 30938759232) (leaf 31072976960)) (.fork (leaf 31475630144) (.fork (leaf 32280936512) (leaf 33354678336)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 38 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 26 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩,⟨(endpointC h 31 0 41 1 (by decide)),⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891549248) (leaf 34294202432)) (.fork (leaf 2236483) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2629827))))) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2744387) (.fork (leaf 2793539) (leaf 3022915)))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3350595) (.fork (leaf 3350723) (leaf 3678275)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 62 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 0 11 1 (by decide)),⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678403) (leaf 3776579)) (.fork (leaf 3776707) (leaf 3940419))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4186179) (leaf 18322391116))))) (.fork (.fork (.fork (leaf 19933003852) (leaf 20335657036)) (.fork (leaf 20738310220) (.fork (leaf 21543616588) (leaf 24764842060)))) (.fork (.fork (leaf 25570148428) (leaf 26912325708)) (.fork (leaf 27449196620) (.fork (leaf 28925591628) (leaf 30133551180)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 0 62 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩,⟨(endpointC h 37 0 25 0 (by decide)),⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 61 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩,⟨(endpointC h 37 0 11 1 (by decide)),⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32281034828) (leaf 33354776652)) (.fork (leaf 33891647564) (leaf 19933020238))) (.fork (.fork (leaf 20335673422) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 24764858446) (leaf 25570164814))))) (.fork (.fork (.fork (leaf 26912342094) (leaf 28925608014)) (.fork (leaf 30133567566) (.fork (leaf 30938873934) (leaf 32281051214)))) (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 22080553044)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 47 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912391252) (leaf 30133616724)) (.fork (leaf 30938923092) (leaf 33354842196))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 22080569430) (.fork (leaf 26912407638) (leaf 30133633110))))) (.fork (.fork (.fork (leaf 30938939478) (leaf 32281116758)) (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 19933298800)))) (.fork (.fork (leaf 20335951984) (leaf 20738605168)) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 26912620656)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 35 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 47 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27449491568) (leaf 28925886576)) (.fork (leaf 30133846128) (.fork (leaf 30939152496) (leaf 32281329776)))) (.fork (.fork (leaf 33355071600) (leaf 33891942512)) (.fork (leaf 18322751608) (.fork (leaf 19933364344) (leaf 20336017528))))) (.fork (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 24765202552) (.fork (leaf 26912686200) (leaf 28925952120)))) (.fork (.fork (leaf 30133911672) (leaf 30939218040)) (.fork (leaf 31073435768) (.fork (leaf 32281395320) (leaf 33355137144)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩,⟨(endpointC h 55 0 31 1 (by decide)),⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩,⟨(endpointC h 59 0 7 0 (by decide)),⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩,⟨(endpointC h 59 0 38 1 (by decide)),⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72020360470531) (leaf 72022507954179)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 11545744547843)))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4342021)))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4342023))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 40134925950981) (leaf 40134926016521)) (.fork (leaf 653673445696395303623195672580) (.fork (leaf 44535120011273) (leaf 57729259741193))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (leaf 18143082831885)) (.fork (leaf 79716807745551) (.fork (leaf 44532435656717) (leaf 44532435656713)))))) (.fork (.fork (.fork (.fork (leaf 79716807745545) (leaf 79720029102097)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 64327134912533) (leaf 4227349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342037) (leaf 47832446984199)) (.fork (leaf 688339999733990172990170652690) (leaf 65426780774423))) (.fork (.fork (leaf 4210967) (leaf 85214231765019)) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))) (.fork (.fork (leaf 15944730714125) (leaf 18144022454287)) (.fork (leaf 34636831121435) (.fork (leaf 17044242358287) (leaf 35736342749201)))))) (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 713101823203226734181090525200)) (.fork (leaf 713101823203226734181224742928) (leaf 713101823203226734181224775704))) (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4342049)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 30239724199943)) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))) (.fork (.fork (leaf 34638307647527) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825)))))) (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (leaf 4374827))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4309293)) (.fork (leaf 4374829) (leaf 34637770743847))) (.fork (.fork (leaf 25841409253391) (leaf 61026049810447)) (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 61026049777679))))) (.fork (.fork (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (.fork (leaf 4210991) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 4374831)) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 63225610018867) (leaf 98414008639539)))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4210995) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (leaf 4227381))) (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 34638307680295) (leaf 100609542250547))))) (.fork (.fork (.fork (leaf 100609005346855) (leaf 100613300346931)) (.fork (leaf 100609542250535) (.fork (leaf 35738356228151) (leaf 35737953558581)))) (.fork (.fork (leaf 31339772813353) (leaf 35737953558569)) (.fork (leaf 35737953542185) (.fork (leaf 34638576115739) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 34638576148527)) (.fork (leaf 34638307647519) (.fork (leaf 787387293610796814962434359326) (leaf 4358463)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 56630151028807)))))) (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 44535523123271) (leaf 48934106505287))) (.fork (.fork (leaf 57729259987013) (leaf 57729259986953)) (.fork (leaf 57729796874309) (.fork (leaf 44535120437257) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 62129454063689) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391241) (leaf 58829979639883)) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))) (.fork (.fork (leaf 4292939) (leaf 61028197523471)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 62129856716879) (leaf 4211023)))) (.fork (.fork (leaf 4292943) (leaf 62127843434569)) (.fork (leaf 44535523123217) (.fork (leaf 62127843434513) (leaf 62127843385361)))))) (.fork (.fork (.fork (.fork (leaf 50033618231379) (leaf 63227757764691)) (.fork (leaf 48934106603603) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557165278745624596)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588)) (.fork (leaf 4342101) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))))) (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 48934106603593)))) (.fork (.fork (leaf 851768033450251791294591041560) (leaf 4342105)) (.fork (leaf 52232909840411) (.fork (leaf 67626072629275) (leaf 68725718605909)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 861672761804897222335639683100)) (.fork (leaf 4342109) (leaf 4366867))) (.fork (.fork (leaf 124801482793059) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 881482221023039860632889884708) (leaf 4243813)))) (.fork (.fork (leaf 4391269) (leaf 61029942616163)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 57731273269289) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (.fork (leaf 67627415068771) (leaf 61030076801099))))) (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 62129856929871) (leaf 62129856929839)))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 62129856700463) (.fork (leaf 61030076637231) (leaf 61029808201775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 906244044492244896076461097006) (leaf 906244044492249402425136169006)) (.fork (leaf 4211055) (leaf 4292975))) (.fork (.fork (leaf 70926084202601) (leaf 70926084202577)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))))) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281)))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 65428660183123)) (.fork (leaf 65428660183091) (leaf 67627683438643))) (.fork (.fork (leaf 68727329415221) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 4301323))))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70927023841403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889607285) (leaf 70926889607277)) (.fork (leaf 70926889607261) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70926889525313)) (.fork (leaf 950815326183454877938036244544) (.fork (leaf 4358529) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4407687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 84122371432581)) (.fork (leaf 110511187435657) (leaf 970605443289473469417939566600))) (.fork (.fork (leaf 88520954880137) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))))) (.fork (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998)) (.fork (leaf 131405532487823) (leaf 4407695))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4505999) (.fork (leaf 79724190703633) (leaf 990414902064898750246514917392))))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117108525670533) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)))) (.fork (.fork (leaf 4473237) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 101717107744919)) (.fork (leaf 119311441272983) (leaf 4407703))) (.fork (.fork (leaf 84122774184073) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))))) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 123709622067353) (.fork (leaf 4424089) (leaf 4473241)))) (.fork (.fork (leaf 4538777) (leaf 4571545)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 121506840682651) (leaf 121506572230805)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 4571549))))) (.fork (.fork (.fork (leaf 88521357615247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 123705863954585)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123705863938201)))))) (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 106113677861009) (leaf 123705863905425))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 124805778268291) (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4571559) (.fork (leaf 102816082665643) (leaf 129204361732267)))) (.fork (.fork (leaf 97318390292525) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4506031) (.fork (leaf 106114751783085) (leaf 97318524526737)))))) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 102816619602099) (leaf 102816619585587)) (.fork (leaf 134702322573461) (.fork (leaf 134702322573365) (leaf 134702591025205))))) (.fork (.fork (.fork (leaf 134702322327605) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (.fork (leaf 4440501) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203714614)) (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 4407735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (.fork (leaf 136901614297241) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 106115557187757) (leaf 103916399665325)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 106115691405495) (.fork (leaf 140200686117051) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 140200551866551) (leaf 140200551866543)) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223))))) (.fork (.fork (.fork (leaf 1104300550529394713165380698174) (leaf 141304358510783)) (.fork (leaf 4407743) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747289221)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 121510330736837) (leaf 4424133)))) (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 1124119076801860423673539772486) (.fork (leaf 1124119076506712518494186946630) (leaf 4407751)))))) (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4538827) (leaf 4587979))))) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 131406606491851) (leaf 131405532717199))) (.fork (.fork (leaf 131406606491847) (leaf 131406606491791)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473)))))) (.fork (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353681))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 117112149942421))))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 135804653068375) (leaf 1163737994057491022556762914902)))) (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 4407767)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930329)) (.fork (leaf 122610379350171) (.fork (leaf 121510733373595) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 138003407790235)) (.fork (leaf 123709890978005) (.fork (leaf 123709890977997) (leaf 121510733455565)))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 1178595087880760525202285363292) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 123710025195735) (leaf 123710025195727)) (.fork (leaf 140202833862875) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 141304358772959))))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (leaf 133606166782051))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 131407277777123) (.fork (leaf 131407143526567) (leaf 127008828350631)))) (.fork (.fork (leaf 136905372803303) (leaf 136905372803301)) (.fork (leaf 136905372803273) (.fork (leaf 1208304440340565946931072008296) (leaf 1208302022488926717672722595944)))))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4473321)) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (.fork (leaf 138004481728715) (leaf 129207851638955)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 140203773255855))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358904047) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 138005152948451) (leaf 138005018599635)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104933028021)))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (leaf 4473333))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310192311) (leaf 141304358969591)))) (.fork (.fork (leaf 136905775554793) (leaf 136905775456441)) (.fork (leaf 136905775325369) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4588025) (leaf 140204713140467)) (.fork (leaf 140204713140459) (.fork (leaf 140204578857179) (leaf 140204578857147)))) (.fork (.fork (leaf 140204578857083) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 141304358756543)) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (.fork (leaf 140204578824415) (leaf 140204310388959)) (.fork (leaf 140204310257855) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 4555263)))) (.fork (.fork (leaf 4588031) (leaf 141304359002353)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304358969537)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141304358772929) (leaf 141304224751841))) (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1089541))))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1531963))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1908841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385))) (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2072701) (leaf 2089087))))) (.fork (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 99515533533201) (.fork (leaf 100615045177361) (leaf 137998441078801)))) (.fork (.fork (leaf 117110001541171) (leaf 100617461096501)) (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120)))))) (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214255627)))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138755) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 13825064971) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 11275493416)) (.fork (leaf 11678146606) (.fork (leaf 12215017526) (leaf 12886106176)))) (.fork (.fork (leaf 13691412556) (leaf 16107331696)) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488)))))) (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16644333688)))) (.fork (.fork (leaf 95668786282536) (leaf 100066832859176)) (.fork (leaf 105564391079976) (.fork (leaf 11274838056) (leaf 13087604776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 131953073193006)))) (.fork (.fork (leaf 136351119769646) (leaf 105565330604086)) (.fork (leaf 12214362166) (.fork (leaf 112162400469046) (leaf 113261912113206)))))) (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 12885450816))) (.fork (.fork (leaf 13087801408) (leaf 112163071557696)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))))) (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (.fork (leaf 16107044931) (leaf 16107724912)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 113263388508236)) (.fork (leaf 131955086458956) (leaf 136353133035596))) (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 136353267253326) (.fork (leaf 136353669906516) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 136355548954736) (leaf 2236427)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2482187)))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307)))))) (.fork (.fork (.fork (.fork (leaf 3022859) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3350667))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3940491))))) (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 19932512272) (leaf 20200947728)))) (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 21543125008) (.fork (leaf 22482649104) (leaf 22885302288))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23019520016) (leaf 24764350480)) (.fork (leaf 25569656848) (leaf 27448705040))) (.fork (.fork (leaf 29461970960) (leaf 30133059600)) (.fork (leaf 30938365968) (.fork (leaf 32280543248) (leaf 33354285072))))) (.fork (.fork (.fork (leaf 33891155984) (leaf 34293809168)) (.fork (leaf 2433171) (.fork (leaf 3350675) (leaf 4071571)))) (.fork (.fork (leaf 4137107) (leaf 2236451)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2482211)))))) (.fork (.fork (.fork (.fork (leaf 2482339) (leaf 2531363)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (leaf 2695331) (leaf 3022883)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3350691))))) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940387)))) (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 18322096168) (leaf 19932708904))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20335362088) (leaf 21543321640)) (.fork (leaf 22080192552) (leaf 22482845736))) (.fork (.fork (leaf 22885498920) (leaf 23019716648)) (.fork (leaf 24764547112) (.fork (leaf 25569853480) (leaf 26912030760))))) (.fork (.fork (.fork (leaf 27448901672) (leaf 30133256232)) (.fork (leaf 30938562600) (.fork (leaf 31072780328) (leaf 32280739880)))) (.fork (.fork (leaf 33354481704) (leaf 33891352616)) (.fork (leaf 34294005800) (.fork (leaf 18322145326) (leaf 19932758062)))))) (.fork (.fork (.fork (.fork (leaf 20738064430) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 24764596270))) (.fork (.fork (leaf 26912079918) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33354530862))))) (.fork (.fork (.fork (leaf 33891401774) (leaf 18322210870)) (.fork (leaf 19932823606) (.fork (leaf 21543436342) (leaf 22080307254)))) (.fork (.fork (leaf 24764661814) (leaf 26912145462)) (.fork (leaf 30133370934) (.fork (leaf 30938677302) (leaf 32280854582))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354596406) (leaf 17516986432)) (.fork (leaf 18322292800) (leaf 19932905536))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22483042368) (.fork (leaf 24764743744) (leaf 25570050112))))) (.fork (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 28925493312) (.fork (leaf 29462364224) (leaf 30133452864)))) (.fork (.fork (leaf 30938759232) (leaf 31072976960)) (.fork (leaf 31475630144) (.fork (leaf 32280936512) (leaf 33354678336)))))) (.fork (.fork (.fork (.fork (leaf 33891549248) (leaf 34294202432)) (.fork (leaf 2236483) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2629827))))) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2744387) (.fork (leaf 2793539) (leaf 3022915)))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3350595) (.fork (leaf 3350723) (leaf 3678275)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678403) (leaf 3776579)) (.fork (leaf 3776707) (leaf 3940419))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4186179) (leaf 18322391116))))) (.fork (.fork (.fork (leaf 19933003852) (leaf 20335657036)) (.fork (leaf 20738310220) (.fork (leaf 21543616588) (leaf 24764842060)))) (.fork (.fork (leaf 25570148428) (leaf 26912325708)) (.fork (leaf 27449196620) (.fork (leaf 28925591628) (leaf 30133551180)))))) (.fork (.fork (.fork (.fork (leaf 32281034828) (leaf 33354776652)) (.fork (leaf 33891647564) (leaf 19933020238))) (.fork (.fork (leaf 20335673422) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 24764858446) (leaf 25570164814))))) (.fork (.fork (.fork (leaf 26912342094) (leaf 28925608014)) (.fork (leaf 30133567566) (.fork (leaf 30938873934) (leaf 32281051214)))) (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 22080553044))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912391252) (leaf 30133616724)) (.fork (leaf 30938923092) (leaf 33354842196))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 22080569430) (.fork (leaf 26912407638) (leaf 30133633110))))) (.fork (.fork (.fork (leaf 30938939478) (leaf 32281116758)) (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 19933298800)))) (.fork (.fork (leaf 20335951984) (leaf 20738605168)) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 26912620656)))))) (.fork (.fork (.fork (.fork (leaf 27449491568) (leaf 28925886576)) (.fork (leaf 30133846128) (.fork (leaf 30939152496) (leaf 32281329776)))) (.fork (.fork (leaf 33355071600) (leaf 33891942512)) (.fork (leaf 18322751608) (.fork (leaf 19933364344) (leaf 20336017528))))) (.fork (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 24765202552) (.fork (leaf 26912686200) (leaf 28925952120)))) (.fork (.fork (leaf 30133911672) (leaf 30939218040)) (.fork (leaf 31073435768) (.fork (leaf 32281395320) (leaf 33355137144))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,290172304045878823540396034,29856974738307892275596510602104836,2795589178279578608743152335584827031729545696354209435665,43567507215594198805125342282715155,319035490642062546810317962949732339733,42512821916204311943080085215842326,180786690887057399296261342489443831832,180786690887057399296261375476134842394,32886730854116157514563312765433374896712696565791,4496476306026850073976747790368,29856974738307891843248747082846244,2177945403340812686520137377560824216293414,1644360053834124851059899494347431228936231,43567269502090665129625028923592749,196739373710084838569004015051107209265,3169205089899514502266808700978,145237708852,3644650234838908657026756775991,3644650234838908665822849798201,24989711405599679413259709092335675,147387617340,29856974738307892383682901658996797,139865002051,133428187205,146311647304,3644632100508856551023087980619,42918648374063510722972253082226765,3169281252668872079474821173330,196739374274607258476056057037340282997,3624840776063483376198047174778,1644360053834124851057981014944967000494203,2341312181351267162220056653913155284963452,196739374185455023761037313553412001918,24016036828635119678110564402598016,3169205088866370713557492830341,2177964678688214697677821434983189379027078,265862476172014914599720371987679809671,43162096766047774152942870219264136,24989711368122979023220606944546966,43242750948432238402841872903016629,285804709538530755002259443106014761143,265862476172014914599720371986606067902,1644360053834124907879560590187592115753155,265862395022569459364472591800288678084,334986226650931677965451236856615932101,32454242362093741088905258800255179,2911758290802637286683556647116,2341300877963929563555027474510490168103117,271180767438245461506337321580575330511,4912455596463784758257670164689,148459851986,37321971159045143031472553543995604,36348465030176330186136438178844886,38701234458606031571804503137128664,126831086290850802873367681565059261430944092999411515437358550251802097130643826236199130,40891863459700451058728490971697372,319035490404374432932769850692023095517,149533593822,34887794776707811614253449079099618,3961659608259324773984574607589,285803329997958016003047179914728378598,42594189297145527381072347183255784,4912455596463820795857493037293,503904675480166924840858179190323283762595592184322331189298002690795375431922,44542568424457712653901311507501300,196739374274643526250824648695112405239,41945152189828673927506035142103288,334986226591504507170974256626002563321,24016036850396227171037260188619003,2733473160643470340087429075196,204715715923870748239973569215937515776,30830530399281991810323858977591555,3268289863133308068728265838852,4912454387537965143628763894023,291121134486348403863161126539186868488,496667669902834662626884992627280289521766218142719795936831903690300804829451,4476666848432088471460024291599,24502874109260193320881697697501460,24502874146735860711267074377715989,22392612138036380899976930207600918,200734117808355358642840545602935656728,40242836263157024156072184019194139,180786690877146625427060612515202601249,493049167114208026240671047814927360173263834565103254311646587383844652716327,32453915510862602248077773164024106,42837340469862738669863241236418864,43486615319706200879726026239840563,495763044205707624570910992776068483013574849830704205031321374509030116692280,499381546994373755677897586057589980133989536851505472657554424009277401993529,45110475893359959425771834543509820,45434994447018386152554990564086077,138791063870,138792374591,138791194944,138790015297,138790277442,138791981379,138792112452,138793161029,41944676733798531495709248820711750,41944914447302065171209562179834183,139867361608,139865526602,42269195287456958222492404841288012,145238495565,145237446990,145239019855,145240330576,145236660562,145236922707,145237971284,145238233429,145238626646,145238757719,145238888792,489430664325502400412911806064237295280936844101117260684365804689806234227033,489430664325541895133684454533405863052849147544301986685413537883597367415130,146312434013,493049167114168531519898399345758792401351531121918528310598854190053519528286,44218049870799285927118155486925151,140938350945,140939399522,42593713841115384949275560861864291,142012092772,142014452069,42918232394773811676058716882440550,143086883175,143085048168,143085179243,143085572460,143087276397,143087407470,143087538543,43242988661935772078342186262139248,144159773041,144158790002,144159576435,5318318563466990818758951768437,147384471926,147385913719,147387486584,147384340857,147386372474,147387093371,148457951612,148461097341,148458934654,148457886079,500286172691500793733871585908801786642180905163521063563064953190548090130816,149531955585,149531693442,149534314883,149533659524,503904675480206419561630827659491851534507895627507057190345735884586508620165,150606156166,150607008135,150605697416,150605435273,507523178268833055947844772471844780883010279205123598815531052191042660733323,507523178268872550668617420941013348654922582648308324816578785384833793921420,42269848960903835281478738002481549,42594367514562262008261894023057806,43243404621879115461828206064210319,127616597381139409817474135336864092560,43243424431337890851080237217976721,42513000181990477314493308056506770,42269611266746657269405941041074579,43567685481380364176538565123379604,95713178291731974308605838146675282325,43487744333112172858460556668047766,42270799756893072633023721590886807,43893095480028267547037878207058328,44217831937731452542039522345357721,45515906152365159449172146427662746,44217990394058842542234905365320091,23366871025121762210432779341533596,40242836246231619887554211526119837,365496943813717030486846174210068154776031660518369165542076973650630975164830,367306195208053387451188624328391532978761422664427319618919922714645780763039,37159692081219635016118158491750816,3453613975693117857172755741658642455862642666799731663958980985769521333691748769,3453613975693117857172755692618785148154199199332626795149087109969869423816479138,30830976061325863755319075576123811,4912454389308942646688569790884,24016036840724377838219262232367525,37322020676646271670718814619046310,32291636424574613711617968346075559,3169281252668908119266956415400,3169281252668872081673844429225,2852329912262680086762054226346,2852329916837526664636671988139,4437086614293784211702045217196,4437086614293820249297304687021,4417202202117578852661522796974,3763492480381300689683561189807,2614577723545570838075144278448,3644650234838872628229737812401,3624840776211147409582806471090,2674044787859293618926168248755,4912455596463784758257938600372,3941811461496542637806823084469,3941850147122770305940413682102,3307908780684068547398021353911,3307889435804919377075756274104,3307908778618033211142551572921,3307908780684086572792720855482,4952064842608042356492755145147,3248480404358026903089242706364,3248480404358026903088705835453,3446541139975180761164048896446,3882421773157893877671758270911,5051104882929962842485103202752,4575714142308998702820923478465,215350837716757361802056450171237142978,4575714142308998702820921643459,4575714142308998702819847901636,4575714142308980677426222141893,4912455596463820795851050586566,4912437462133768681051288768967,280485769175762097949789580204547707336,4714380351523042100809141457353,4833217761362263787724288037322,4833208089955706870690890387915,3406956073380423191238183489996,2753282622960706514065220506061,4437086614293820240499064181198,4437086614293820249297305211343,4437086614293820249295157203408,3803107770711898492090389107153,3169281252668908119269104423378,3644650234838908665829293298131,3644650234838908665829292249556,3307908780684086572791647113685,3307908780684086572792722690518,3149471793893482829642153791959,3248480404358026903089244672472,3248461060364195340917863092697,3248480403177309174984658391514,3248480404357900795702069694939,4496476307207441694694159094236,36348613611995264012428742509990366,40242836263157023597555461481075167,4437085405367964597072870511072,25962722369331634563314672255537633,25962752096817538851015082238054882,126831268482783738704264858611392076151940865446852719235559242544326686585269444919693795,170161873905298692911994277552295711204,126831086201922477013973544895968497753804767660802242344188788725342010983579789465948645,16414829489969283978913743081716961672618578406,4549711394572603867728902718383357571207631336,26611551472501989515868194491077098,2341300877963929563555027906856054395671019,354244615838900883189965544579389297133,265862476172014914599450145013847560686,1039013190027549266857549076241240020098596442421065983032290991099750310037193780209417720306,196739374185475575647508677245140505076,34238985495089327314007140776120821,886073374391403111043590286459438851384822646024966648,1644360053833649465157786344317817163551225,265862395022569459069324686621476655611,305740289611161948329642283204863234557,2341300879343272067096962425803878253695487]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 90842085090965001005592443777995141659350619638444449852399717621266475122631634874348629984245863172582371571305902966882106269975867652190375155376844979770207586453951055883171725332252492206385162631363924467502068883515031645180205958329531591319339380091679093520013650868883981048432506584776251906449745758618342416183025010674251429414731485046890319374828093688712345911977285719030707202907500311856299416351459948031872487526936789194581557266687842518165200777140449612003585833167050136644617552526175326006177185115020894708277615295367669915439292334311233519397537152428726901662396769109539880805378271295932312056801501766731875752775387853310739736635602499849349210458747067378023180131551256156849997383170954788119441240376811350691370030985147231295902903600368698724513487918466986269754600774139389178217150757848260588310253015923960698846942908996734197313159308225228243102862979628631371201862654061255404516288555125846533707316020686829661331882689539678865244475088532174794676683200941826949297958246921296922869426761954084665832843215720189829352357623238042244364043411000000758326638776556582362233874661304611305190482461353370384005796806411327565044217666410784847705441840862177521923247940935464764147437350116788106798283071792800310859779664261095646437895869156746360272340551720778457423159612005311462220671308664862644758965947176371983274621790264123942749874678956528468964509807964178918576195454173291786820474619056639063224452134839046968562350199733789353520535824001354563076720309004805814962505656607339325793199932773817979503548409122821552558649175228177775691768287351255538649559130583315795727786995524132850419399292529272290299534081877384000824146201296657186431755034600603668836130606410373391668475926873103271159155046540121658852441517240990153316096942715876612976220372811826012602279111599987865303537978705798603338218227427926342566967973752983668576680038648438728089599486917332085391657700970561092665792138348242217948647238428233922985471960701303606544960009802185883406246274297456259990224001857389035332271025919741765951943412921038826172131801883750449794233526509982290629864269855365457256832931366955567034151381656842889005856621403530436783281318798007012983482922895924546718357993675222016778469841901520937021589929795707761579085035995033671393611651293747984390389751493769681454875953286296540194925140800826712823832332513793071242991241586020366616012100045520152005006924239047855001096186341242268170933114791973912898325124756347005686434161589930800973199332363079295758461594709458584124470862683599449776269128503753951872226445332382787508799233274416181199563465634546585210901925505415366582910909452692352283845670178005109776228221808825287975374670216917088613750999842935929935660765870770044656755898205437112163810912065634123662591854943444852075999657100268434846581729992585628608301084777483039226370914941114838115863058374071102407116498439027912095697740250548734540816849016769111508413115475662596779998633479059518425193010545134159666049799135431020916352297749425101116537515704236993733566425419152223264738545372840501957600522499420684984952746838048314462882569724913327243750370475092084062224759150037938365631033854954273252742014613201842451939370200201951159251855714913003394390511355252873191479745557405862809766281121070542118657110255701074692233852637900360428857242499521464616808455239037852777127965651774347186605358138294108775737678262979073242730302331258680943689469058954050648208463697926590559006424653608225160361994148310017939848456189060540729042268227322235497538917513233754565589046756573038126520196065244215957648571567582953991457096916573590642132206651336835626127208882080662235040487296325520991396829440990040964864035048131163967636665738788256167928730484374528643627149947126886509329753420503236600323481550885585669177195317959976539627813039130577637776670037767684313411439602114996546600034334145231170088805198936942761295910354928608891118325858033143572764549414771307967755769399290455617478719357881224980006555944680604767856004752767380424874511473346750051740053379638584072828305408614)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [265863855375867962913309200399693517316,305740289611161949215212099532488086022,372203474579307724337596985681841820168,3479275619725248328983523385117586881175982602,319035490404367179230296328083927470605,38944762012251852807179409755640334,319035490404372015524014729752478749199,1341079759840499971006083916684386130050996685400183312,329669314667782341296265610299314704913,3961659608259324773984574411282,25962752094399687139712835882324500,41378641290187205579067107781087767,1341079759528382104999911124498852189135359725388960283,3763633938869511260075741549087,1436853423636632838569864403081850229240200482384646688,41378641290188386404907991969534498,41378651200962255605644567039119907,41378641290188386404914592797889060,319035490701512684686700505707836346918,41378651200962255605644569186603559,41378651200962698327502338215842344,334986226650931676194744017943636218410,319035490701512684686790593093546545708,10544832519685995402349798394182754131959970044217669390903,26611551471292768548348385963545144,2744207168724471926019010336589917078688314,334986226650931677965469251263178478139,204715715923870747649659740058528387644,24989711445502495691966087917867582,37159860451945310204367207345001025,499381546994378696008366178832749063900989648218663331404978052139749716267587,334986145461851586930250754379193520709,372204042546194121397460360335843201608,32453905642403350847595833979310669,27748455804794756830026510030836304,751327671079381300143742187551609514912241527158018641,36348613619248819002193903611187795,180786690887019922300633359198328099413,36348613619248819020188510105637464,319035490701483669729178006070387282524,4575714142308980684023291908702,25962722369331634437194090674426467,7405904491031576252064866961809039751220057046279606506084,265862395022569459364706778965074809449,24016036887872780005138174390309483,168821191800840131848027118312841203506587338117742,36348603708474949747400941826478705,29856826164950110480508988338770548,41378641290187205579067108586394230,319035490701483669729015869874115711608,16414992826172372786782687032019830715854656125,2901980534962489597410538748409165874565758,25962752021863252519134941309997696,36348613544294532688325962169225858,40242836246231619437187652528804484,886073374391403111043590286479992213703827217709568645,24016036887872780095223363494253190,24016036850396079687169859078361737,32291636424574613711635562948039307,180786690877146625427060665297129738895,4912455596463820727671933407891,24016036887874255834744861137048212,265862475864986437616253205729169937046,196739374185465904093431864012539433624,36348613611995263976402144514282138,200727545010072261828227523482348884638,3248480403915305045320213467808,334986226650931673833344533357150343841,334986226591469448026535107444248154786,40242836246230734317731287641002660,40242836263157024156074383580238501,319035490404367178935148418506528133798,25962128096456232452716146101064360,334986226591504507318584238012697940649,334986226591506929154738201590283113130,2896566593230623149382910917205576727466668,3248480404358008888690196353710,88431287059663199562113333663126607758584455467695,265862476172014912385984982352971141809,181454388682749623236625799429826548405,2814859607345103689718300023759741516878518,1611692281590009235987237189431478521696951,397739251164516792961962682,2814859607507293618933214021940750292456123,446096283949101959950209726,353583896776798888393265819896591225536,26611551472501694385977413647635138,13630809339457348391521168549581509,11683460271360928952060639893885640,196739374185475574466917056527728808650,489446787209418713818455807961243604762347507861887881857301892538710990000845,138253991962742876746046859520825103055,496667669902834662626884992627280289559880502099504665749509075815724430922449,18324393548121210606157674986992317743088839978241910047767209420421488945373670953304100079932114,18458499774587215163161071840443060744943502348470513294891589090764285283862290462018977862783699,489430664325502400412911806064237295319051128057902130497042976815229860319957,19148843016445345784024781799428824,116933333942393845466827308889964501684876515513049,1611688953327396098991765575042434561315546,34887794758573481057614517123650267,265862476172049973448723401007897776860,41378651200962698327495732555649758,137187070687,334986226591506924726925142144591860448,354245183993966258135752028319805182690,500286172691500793733871585908801786680295189120305933375742125315971716223716,446104400660633770826765031,59463377576053754148239326183505758960565624439221719981626090,6699966395648940775335718080620203115709363086050396319964841934328557,34238985495088146722386423364817646,36348603640774365979214356245156592,40242836255903469112283620210807538,3307889435804919377075757355764,285803329829580036330057194135986017014,29856826164950110480566163481203448,7405832655303098032862185503273322958962461807224272720633,29856945013239396436858044321010426,200727545634048443732645679314963469052,3644650234838908665820970750718,364893775406649245656377290278042669824,41378651200962255659665772335010561,3169205089899388377286107468549,29856945013238510993142506262532870,904032306555553959089378854991524403604803207920096012,329669314667782341296247521126498341646,1644360053833817841928238240636792017687311,7405904491031576252048251611940966137172410672213540475665,196739780467530425495439910442933424915,196739374185465904240951760211743478551,29856974738307892383735682780533529,25962752021862366931282223063634717,1377018814961397298710094143134070100016189727008232222,265862475865004573717246933364547752735,27098388727737259745465289083917089,3644650234838872628229469377315,29856974723800044570455812294873892,40242836263157024156127160138371879,196739373878445893723133114597585916712,86379590011949863611299119581863648680656524986784803683832619,196739373799214103545912165580394435373,40242836263157024156133766066606894,421583737267226300924408653884129046405541894449783544328837049801027625947951,200732819070525075807874669437497316144,329669314667782341296247591502758712113,3169280052597579692217973642036,196739373710084838273784041277499872053,196739373710084839454447730584065381174,40242836263157023633650230003929911,180789044280397931634582743388680098617,4437085413632196022885269639994,40242836246230733993472114470327099,57868744179562830861597193530148325863003932300853175597429772981887111997,35537247862103076625400500556862271,180786690887050145888953636101090939713,271182714549567412066571908728794911555,348267877318712142683245419468543038277,4061290858133156872007050732513409558713614588184189024702747342201152809395295047,11280538133259982205459231384879482356524236259778277806920,3307908780684068547398826660682,29856974723800044570455812831875917,1039013190027549266857549076241240020098596442421065983032290991099750310037193780209417720654,212686864563100137711684613937781183311,354245183993957793293813470082250150737,507523178268872551673002753429620499673889497167645660383360284976878262686547,359053624936848659371365206,2703702151933648721566110946136,4912455596463262281318677255001,285803329829580036329624637465257284442,196739373700178900107861774218004009821,312388539099347892855931011531362997086,29857420400348812579478538015904619,26367786158194048610117759833052012,22068687851210498055109441380160366,4437085413632196011888273789807,355546061144855549454407854647941901825593424331470358513742973180656678081392,36348465030176330186136438178616178,196739374185475575499934724654927221620,329669314529122173021809283954405446517,2700778631646068291820592459300206359778168,3735423892741089975288115939112848551771655625048462402597484263120782853886448505,36348613544294975410161736666747771,981873342138933371907235151074264588857644951395210126,93181925579086841238984215058999892541677214536599,15482310327383114869869817492183654510962496052344023723655857998698975950144017273752,2901971893439053865579837921443282954589081,13732644744760477662857886165045544297675492750495447061403,40242836246230734389795478748697500,252563623901301424001135972225541378973,334986226591490001536878406972133348254,319035490562834384738901588312830514079,200732819238886146457214738907034751904,5051103673118321141768980501411,147921341859509855069545695861062099988862982332440617001745698909665577999517571141726597279747150809,29856974723800044570442618959860706,334986145461862468295644954169500767212,180786690877146625574670626888589120494,40242836263157024156111775565616111,419654085364743505493103160735754218598453471777755704294622270448,33103031856013376667005101714084849,27748455833809861944499745350947827,319035490404374432785213912503003649012,3437806266905729277638361987551146259218955137440287368053728524801023]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1145273083138545755017761301888157867957082653619013636443338710647047273038174906414333031528881120003668353501454798059587183279711711246570434899179135849128918240517419801811946821566380436202857805357162791936188256191566910029716151926492613523846146369048665523525255794554791582127113882363589206639095006477199779056819074807288675615626902681085389281403633863014319853322499337287849379838697380254334075034368179757745855781162168356631684566469043023642694244065728926285742622960376374119568227315008257616473139623544135701534354665778741167129193542197380916211053892998434370712174776463687189053166903748707312997483753807888478327342581817862448031839047386066151189848057983275711399460621209785659418276881875891038819923042268947045048137616289382869421255846504075074555877946498638702331884476373060502857822149882917033763415853544295916112308153760659224775431424063079912022202755114624883958337699823031314940957040828328045349998829708680447887332472520620761423775461363078361859223471018060777104005382440964607992210662549957581311988144929828965854394072744061999875720038591116424495941058063681244643901051735350161025525610084302789068141304593481398016704029160606262111054774950394854667609549777154674598224492898115270972114961992267082617772646634567306574728588691704810264211285960113815730095272351749764479802774456136290497667082761849440872773359589394578281878212731229268727975828686955883096638226943049563581995523298487634806821158172396511726330137121343967172974534318655074128791350222998021738625721407895860315357953236240176811497499117807304552993422750708775274520684880348524568086119490492849743336314062008472453273413872216791548587773330290696227557526020762687086653709338065135814395115362492043885530170757821022225304938587012389853806658975423346537226735343305892409869588650274809543232581200716305679955782458208600418108806482615249414293613576919858049724622666601264675058579512056064282663973080270839082523990922223681612949204761933900983314983695332109043812715972653041062313934427415511833542924382618668912290753803596536125074674813932639336806376651752675891779752421127853123677010315882474736223014666479289425463026210095904690524435410771086090629730180028642002191502466217747551500946827584324379496277775419134083150333134322868746058731718554957329917411322027507996603958928378817963885108558119321296762848999846314224126737634164203947464228962163001865156159950899784272668641090254554669149029438094880187367041112336722910652147886585841111415273206463268790170680349968864155389721660186074869136487874962615982535878947489038606783910321187675034812281095615915969654931749403459579591340911116175395289733181311917139155099948957889263062502356283175532388567269306456414305140777232483847304248870915497629306643334450234700244756011837047277062179142751557633852031371725660561425436898670225880918689447790236897845342641073923064093125821086751146379425063408277210087766933607064284244573172592018443301038599871343519516605443497093806449574110825733025119961101736500063955729217251782094038047976644629056732911360362487047391721028892661153399746704067735873419374630006541103542354898383505199379920642206502571665924495335599225904567894668234620374920715238235274186462343464181384773992179607573367839897362084373441726773486342247617196846631961727702636986251292463782818904578949835627968581757658413728049012479348860601492026935148997187135254860204226585277052202635235623348706167711059834371579560938743534430657337947650315196992115177091677689422126510496215842700250334411769991559341763648791432774541395598526709913837663450180270061044190694293057396204716639454738074207954178596571030488180)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [196739374185475576975818374537202406410,40242836246231324739686415571915788,2896650335486922270927977336381814061732913,119857585710319015125355296985217002404918193132594,319035490701503013280161600873924924468,3644646608061341673967591003296,5051103672675887553964964517091,7405832655303098032839588059269133716424428897701885908198,40242826342710420034693485685019880,38944752128075679947763143794496745,33270094709826820960665570415954417941730167808508743996537118266908054006644972721400,271180036964489387983389212711083316473,334986145461851586930250752172117202170,40891863459698680045124049199437051,196739374274607259804365754329939350781,30830530399281401352353118770599169,4912447133983083493446827644163,271182714549567412066698020513477563671,96425601330002597275434800569462985185625886121585222656365907,319035409512424131465748390855910102396,55661182876506036890938361972925225726295194144375898094568521934838699402,6794577987854716311477046054584403402316788965857127213515499719366033,2943916169519694873247561717574021342166095261,265862475835275876673440246468148991392,271180036974392908297564157524103140769,126832664776050025063247042582190766320991722622945467418061488933012174153554100356715938,2613538739826791912954188502699119161120164,38944752108732128964168327640389030,18724891117356381246606741446471167215927826477227688645688982117700945773484655282588141027333547,41378651200962255371417799433360812,6794696478645310356579322615778997319527008244667612391934776731112877,35537218121318102842218997255214510,904041075565377960455108869058823410747661837083612592,37484418617267437644061476641084851,25962128094038380849515685307487668,247185130805993153517502660185349209806962074404956146797559987625060581905365543086986680,204715716399240931513455381269547980218,108524213413721979672592350405842613943800015459779,297767842768886324823232579614715319748,4009416002154798778179178784159589422794454701846127770333921969840949108862096837,36348465030176330186129841108850118,36348544277686380020871756803511751,36348613619253541476771960405857737,2814891514334511264904423498508034680886730,2814859607507362968965365026380577339708875,108524258173145935311373692187889221404084943295962,33573948000512505281558974598518520622831022992367272264659959911181600872932284306915,271180037271470711399096540311254210021,43833319174157359093222,7454914019547343963999648025918523769697238717601225081080079861945833,271182714648602611815201425556213863914,36672854822355668758200520307480043,493049167114208027647183210226743747625461009008681719659985232636866332464621,42269383501496202284133504157652466,8440646110385587369989714138503135996780382454692903660139421683477402733620841356848880594021317939781244403,129132172788,4536115777825355249546074101237,54455112777958980425206,817866991656301982649348194107358537564831941883506027601349842423,37159692092101738334143883918808568,421583737267226300924408659870439752912920247412076619134732298311727321978361,1426203646406363384273394832890,21905774902143333542426947486848507,32291636405231357677767748917237244,23853123972658047252902510973785597,203386325559850936588295129537867519486,36835133924361464071286379633546751]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 11344522199006385568206339258215375222480538299054000727048277702133137056812510704413890666561303694378191933835853987941949688603317584171575544147759830515313169513920666358200400664857111689826230661263576305045372564229272572968693037681013512927680880309633390885055063036909804206559947725492125744468551729522084424570807988930907111149429717844024654744605103763049774672470823321969158308368948720351454706656333693999613521879148413975819103405852072428870347436456136310028262677648764029492510889928492274417300281197762444342451546265760392469786235928936461362917749811897416361518924185070831258891888433893870728816619741096540316240622023579914990623825879426347664724591738496703687039599456724932023084450384112010811316957853869086085333550610328985686952315949741116390251317713412344616710858998892215766433056675367901925587440292703465894672495830557884366915865554607047923353829887398740356181941768340640029825295193306707449290239035191276418069724813933559948412564057380872501580159133446924121051112814623138210749261454143897496523103969771887982794716571711406314713484411807625953410198968493268332384046166454255285643897464672100962918894816130170649256262061579496452840918107553496898753947872372707034653289539735096756649431859105645969902288799831051747812438196868504012411126286618875837797015084717070153358135851919154047851399354710397427625350006333460758607966076203519128737690171043919027725523455828387483182817314184728176915521180802322259028892846410125761405474351858222172239585250633984259096655440876426402306068223808397598969762196997591507945593647575215386083120635838994001241220691273721902818042552945012838629251864781932698988448081643973787609903071548330499158234347014335768568532112400576556878169638198950231089317926683953221598179855845205433377353597179497921751035364688409676200460332924465642060904200775744841147766885349297888473672297526642711709865247386401377277588426380727619530598191356868761735800529519771458068519999520907041329388906291207089045172587797578510778774851855943584325561803670660074358947640886004434727865447136290762966775981013331706911560428401193613103645418569214662037792057896080078751403779622938489107589871514653792847352710160798441040395809642107999982861269863832448816821726773748700678779669878566532121990205866743192753673324905471496190366512537966228674016464755861834495825529765371553640800338335199119189755127195057590443853679443504685278452297398695590772780241122211245606331493096274769850348063426095101714843193018877065928917873905262269184800129567770911470049222744972850819750066602039899497172241730476088917733987787530926769033639032885856097428614567387415704151550892682406887211630719946521873127368061433683471989767508864380291881420683995769864397483960750607188643520914580263248564180016597840413198183079859080921407275411617264090210224241365564255831970573591014543524229966359297985230501427438675826070634355164710705619728576676539455817889377972618488345564931911273986417544266434347341)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36835133924360283479665662222243328,36672854840491326993900825301063169,3169277632975053047279622985219,3644646608061449760358647895557,3169281252668745956693143197190,24016036828635119642072964848129543,3644646608061449813135206028808,36672854840491326993900826643240457,5159836853209985630387390551562,5308427139790646515001352918539,5199430377267353556949168985612,5556140887739887628072771786253,5278660957928441062175480714766,5159874335076400882013458011663,5397684562711358952885683885585,5159816296010221388152397010450,5278658539781617894542712935955,38944752137747086486667977705920020,40891863459698680045194426265114133,5051103673118555368540612793878,38944752137747086576755363416118807,196739374185465904093413845215983441432,22068687852418981315028874801878553,32453905642403350847562831451166234,181454388682749623089015818043131172379,32453905642403350847580440816522780,24502874146737336648951355551454749,13247584645229733836846057142770467518093039135,4437085410090421160731156125216,4912454387537965128235332671009,265863855375866753692341680591165986338,15577564092362419610404890259658275,265862475855098635551324661907005347364,180786690887050145741343654714395563557,180786690877146625427060645501893744166,319035409512424133236744013890695730727,1377018814961397311337922372282001047773227418799969832,1377018815095212671564847581162046185396555404418618921,110356576607101801813367781867384436560106065499690,163706025371154781616953599482190788302644208735788,163706025333054456176746963439358066351512062793261,904041075565377960457137080297745826716770613829309998,2285681196533510132657742840354781131353221267914640594650361358993100467251755712505037985327,1676260544721728074391595157167801099542558120644515378,904032306555553959086863776766251526758219632680900147,48552154674371923908149,43829788191502278694454,330041766593454182076880439,26773830569670458128924066040616504,43567665721489318332967196431586873,3169281252668782003083959244346,3683345478862422012053469720264511715652618688680789017713002355918852987791349307,14274088616014873714212317979731992635019400764,110355506171332270396682402819027104447519955097149,54640135955365504505682058303346780613486911620676947942676030,862311481966456641026256861575338835238032302225819112693119129151,137186285120,44645776712779642777732498316347599624371610983348382369698555931950013094925382890472942826290751586823531763277,354246319937684888663157449947741394511,1039013189845401809841248258665970641778102754446004033487960507193909699218362590011473860176,23371785381326924665156678481329980860644431442,108524213413721982187621044777635611778373124200026,319035490642062547843335516724231411292,13247954915654996133583310063550663203737409127,43243434330021911487787169801672296,43893095500582367861899587016169065,2221506863867792269269239825649769678378602,449627133865905548642416150352133210827163207644767186350185081528194897024621,26773998937979609843517163632170606,127330230949831005853523820528884395339889017463058433741590514062528899817905024072685169,24989711405600417246976269611570804,36348603708474949585266953704740469,36348613582981044467807019990554230,388070205934956382462776953,25962128096456084878763556424652410,36835133924361464071286388491916923,33103021952493062383989320865027709,265865153430275555696502343447651554943,81345681092,319034273459790959834868912087643461318,297767842154864438412470994213272983328,200727545010089186199406317931283912504,758628827985213070595656854997199123976326431341446499710596814674,2901971893439123215611988925883110001842003,36348465030176330114072247071151956,32845135889649792455804769342016247437841465024213166523985466732059943692749121525589,196744648245797826524243301570888374103,1039013190695334286055413731647783864839854592810877268733382417130342155296472636931663533912,38944692706953794195462355061577561,271180036964461581656322210144965105499,4565833596455534838465156257789,126048834611672275673324870845221070248162585667264078643317718440102667081851793885380593735809734654,329685946253577782270440872717384620031]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 202309655075493660178523408377518294582844833418935101796445437900473760120417587275727599807102301316962575136129928928478662091955640947809684955045166631475816189114130943126494037882095870790252022472445103419144437829560272222019216544554622202645759220117773025186002031809131561788569367852909828281957905090108983734856769392677016348327093180968764552320768957507440196025783425533875138212123100610981054919434553385628618019174818993038173267172771952451262205543332918710419729982889747272291632171087968561654434323482089169787693538508250513584039313934192648932711263557121364727560433198072771400055583876425886397434982540770525109440744523098437729710536722254077505741341223739882323821696830292634837301302316142098727057480791502366497429441510452539857798286436641102330928108763749515892591245266450820648130717920759606680061729900192150516045135804512685689703896264018762842603870907320236757471387433581380282977667256706980564321626931325932582450003338828067630089333619626167101313236705195235970891142657560291446173186765672848308446162171462716142833829283983092468948259443088363637190203086667194676219767947912232743420192841607508712314593824397932000574294234776829832942740530206780896100966307365172574976477663972132676565793752642524493354213840385560767196247005337067457898211140206735494825366237619636206502552670078087147211179029992303656662377976002001479897713849851166329537861342815818577760930305398242533783572064728077394498546952174603921222093507006682353732287742915056301243335792803219358781699598599921998956709331542504696589602605463372711167416992093776939099103567364206538112845189965197094681021522223719413247781706855339732052056394787432416552924680021929650215459780218788644419694786994811795494575100785298660720100292772105575825793425444726661622800627111819458983231777820988067805032690568669239408456235675386321288570515158993477715245431690328552184932325384259048483894106383270018025660854079451095303673936169572009336395697087122936369387044656108111668113947272834916444891868175122805845059858657810854825451917384796834173455671753929614232463618516239492564675481175045227755004796382967810864834427830857502604315382739135073717689084394415864501769831537791193905107520490373483820521535675219365324283794517233730953124875637568585827455025045932666561312857373096839487079060244417076304603322977890923784007469314004746520616459051278622636015112658192293857101836203468832228206314658510048402937991345625920377515178292254554651985075438642915778181051022207388663865888250886246896817701074032661286967967034493482685819697378871329300322490338846610925811616888317681746164342712998166215734675207042123900450236200209697064147347961030572930993492818868238595926964447167113615340686599091729585495268042637538514708140485817858749188263158054416992644441689103221726543892455485748991425779364725837736587638886342701609552591622808960996541278233312240986608277611219935649066788624875848306608956567387574126672131588783975186571831269484521143047829672175594097318775148505990077468916697046145988424595135508225360516609119738154286260959313461317581790110728728027109038455651963089564708520066)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8511596051213531626250263561010244301053581944392293896928769159132703900626940788722306839549952,18057427761206718256940228484115470594295599685373960402550847308297089101497096643004112604764163,36835133924360283479665671080613896,1039013189845401777274170845720101481165843389257947354829840600713100903996922712335252527113,60127369418424751415975881830703587925781610419042801593342845028206189005149487095157797898026176372380730398730,8511596051213531655883992148791525001719993384268748313904043713355472266299244873085990562502667,8807608129782867063635284601995147772869231734731281099947362053924353223654554126936129834914995209838860300,1039013189845401809845002876099883337530912920829037711616807655898297218162985797509488121869,1039013189845401820701836377396860446737880238519086261747739331224756811080725502902313490446,8511596051213531715189448020820163984266934614812117431873933725862226601685118374110155757918223,1039013189845401820696756624667655373783195505073207992457527775373568255702725303817736886288,1039013189845401820701173809747568552614286501956307667304304024763428453971429900576828758034,1039013189845401820700732097981373956531890677581121937675347153789209549231899499026505603091,1039013189845401809841248258665970641778102754446004033487960507193909699218362590011473860628,1039013190695408394803543855410698888093140091333394840246739421388836840224884057659568363541,8511596058176178471365949289658645420768432121267523548827749603145616025624464977268767816488982,1030352308396641478108173491089209706856493249090398032923861312997026608592373725443512038973286946248727,8440646110385587369989714867048434743695913468533769977202347830995623052284767802869685958369463533516167192,8511596051213531700357203985798277090238682764294562770970059235420395054493999646592657500215321,8511596055192239052905423498237686584433684198366033743431955845270161699066596563249391611746330,1039013189845401777274170845720100677500661830531975809978926010656560067392227213299333797915,1039013189845401777274170872683340764369169854999547922176678316522813320471756135958395295772,8440646110385587369989714867003970581428784049491118718959011674379967378173161826278534246110424891734431773,8440646110385587369989714867048440171450096467730430457092270113241303674315299004771125307943713904444119070,1110983392654980002994249762568408141787010774409220830482951042041670650070139459739942445601047758575647,7339766774710519918403699304812224349684251237633821588260847418447642748900803947972369557383747887987955744,1030352308396698516110460908587074793844970031881679310199738377000087629457534404690762078149657005463585,8440646110385587369989714442089619997071862204098138339447509285214807631659778730937160677558401515804760098,1030352308396641478108173491083781179677903211886773950308922492289553903536966940920868286520202952775715,7339766774710052663082496003592246403723032461267718208774953754116907090216082225399603581093215173635282980,1236408824676999465479518726242889750933533906969420276673155463901351249900794677806785728302332967983141,7339766774710052663082496003592246404275199142124479209682189791230821460955819552379685342349036051161946150,1110983392654980002994917569866729443389938992494109912238180288616336447992577812634274065715058709174311,1110983392654980002994553319449437450540387497962694744970660181607518603230997288814661283757065742391336,9101175952629596184534364732348278358407750085219931879477671028543897083070796290935610474051704741538895913,895967623865973225473937500438506641079471735994594507907098846938099009630464922966551480722357561595946,1110983392654980002994249762597356495447585727841227819262598363278492577635203791757020104198509050796075,69726994888208894274077604926805630780744392065668795744327078447544256612090295536579590246976002092,566472684232656322357826619062923291324685082687612869886400723131753330215718307615514102858120600532307613546256429,1110983392654980002994553319449440873806575506082333312609567871012143018981047485326392644369080746842158,9101175952629596184531380792929819638554817791731050954437068291639112996766153507074251517069629541285697583,8477342088241495263770360651222739858825249335888857985464346605329696499903162355748694215865827180612753456,1110983392654980002994249762597356385019644179192207220306504566846085338417460237030835221598121470007345,566472684232656323178112390451425291404448262285038680397420594233031639274443130069490921924317216758313272495118386,60127369418424751415971807758750918953609073527665984042346892888593839157397024112074485940398932127048746473523,5449923915134700992836385072622869169974604962712286268667042881528933393552178467289715610351050324495669300,1113222863857277271901085976509600075163865438138110749130614643309932586709212336218845972991680920950837,315254382391991766579080182284069894493516545569660185143810599763706530216945714457581273864117229052046815749740598,60127369418428579171563106197295052406456621727636593283983325196174957021826192830444209005701070584748704340023,8807605888944165685834627288600394991756874189292047255485294276333147969490855168970941145756507981788813368,1075147203240287199859877921456876489708379606073064250450774601487444238791348680639965000251298716129337,1075147476780135128662683922512015401462935247266693026582730596258136758663403422102826394437840712308794,40242766921589124758391021220960321,1075147203307044946854897590749836000566148840533159175325552821766282036088009891322911620058644459624560,15386820631307650839028914898098275174166237935730757453522061053404728157207946751260711725406322,2177945402042579981707936028535229224818804,306407743592112950052749066005082708092,319035490701483669729232066858370209917,74124259742005761284287242812440177020685342782449750921812101,108158838135073633576611406277905128521599536961671,40242826342711010330506043954993288,1379979449092967072970291449222369611018730123967961233,4009416002154515664182573515278231923521303006686750642330070934703008426228455570,36348603698803543262541502466758803,1379979449092967072970291518548220736819640147493623966,329669233399483760924227053562556225698,191842652128767308475610779109054196392589065820336,7871783135089207699740047655433101289544234066405268494516,2341268975356205881830385299460412090521782,5120677323338031513768032311483,1110983119115099470177266518447040372833701209992510994232507389077616240319163264198789530813603273840829,1287202231928277182200142455520274339261030427176409280,2814859607345034342104000622520375800076481,9101175952629596184531380792929791594826854383310395694096609024692156278510343643059140997673407141814802627,29856974723800044570458016686971076,8458996340152376161277864204283225847807342303497514583007353523602724984634236771828387233559662567302404295,1662423285405233356203347275140705097294715152431147137052871399187821969784647614994278258894,1110983392654980002994249762598261010716810711968953868626884941126189010172660553937393483973183291332815,171568828606760886467925775712182906559616712970602995047949500711159502850263997532455159238024463978922469129365281136084331783436672014552,108521135589658030588509201020270451244575123151117,271180036954583449817358817478283368719,297766625527204497327623638917856631056,12176773166749205293149606638955310836053285137,285803329829580036327895253007712360723,21905774902142890748511584419682580,180786690877116401986188154424785017109,32454083870705731396463146419362071,40242836263157024138059985339193624,25962722369331634455210688206870809,41380681422626683683338592564222234,319035409512424131317327746140977764635,567673484587643898212356878976268330534809765617953247984180742286380072512193364084867146336335088085534114287032662,2384862337355084324319774098459819037628781,2662074991625108578509290021360260258948249869232153614008205156533793673039908620609916856751030003349001311491273015725379624737175,4565831175209694827199411788257,15386820631307650839028914898098275176978526638743320884402668014141024093519663848375723589999085,4242450559833754347791381703389301129784479781863542594030,1878369986472810800277679412043708228732345579108056839346211596036443528664821256486036183551]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 182912589089304576639978727395475945625605819646995877038833921009106918679837166925555932111202795458100085377809628643072387527034401406574127727811450452240946342773085319662073554080434934486143512616180953690612202439702038754442925872082790219512253945553352064800858375212506589609711212275453926416881678625045755373667325514584668108293738597476543537106462978801692580552986175600720734751608474777782190698918840860079163475317912178096369680031828734640749645561213674169902645915124348587192910627569852045681159670139515910836590218013387435715790369235644515136820355029638368090423344026039160690569149572178190604229490573107128225266579578433716583506081220606903553856135718783612206873839729753317896415975924235061336656785370591264435949714737809542047722850933545955588957000605994651182871199176289553844632701015973779437859944636141102443510723257727725058944687093898069579211509456147366261448922362566705748113851263567565438987819839610065795572465770185507978554724958748433346336086663766680927680470361781966977620630563821816999276847849423329395659101144390697624790021555070178046357586739335346011584771621102368564056641036942877300495363571330768234146226261674949058180796469679719481532681305700471593981634701481486697973201676404917646108375805120985431065574423829122365793610722178277553979037684849297821503594314472936959645521679455841484719575636404739654606860637430626016292795552056809266177284088358561629679539585212882612916491949646552896241673949336119797492622666522913875877590735671119968133944072087292741290175896841843138751628366080215387515749096757657789582757931147123464860850739500515138886112286893607135600217098601225556657918673659256196566873699802610054291031272345126578638492682097813118506819136305056794788252214775200633240876762822235757764711679933934170623818455093923654367222747389073496890162252953910875470996632436404949076386375857426367078273561691989273517165120195136446076223689827729231839486453539901900194285677048332186019707588322580719998034817891733172105742443295781619013791274244118800006840308567251182937618321325745703537240626911494794359606420459006270221415440854290306378782042360079795849782100208548499479968401122012048135861682901880141907214730523418132424231357486663768818043222477509860005058010358618785412100440966972929797783917122778784713380865844661782827362878641464644785556959257192489595281537776452953650466555380555698447361206356923512149791402095773150533426291796265193054821012799380351490415049131643112114884680812283460591058016625903311907563938093047523357377638616033313668616737266296711532349006600531225618860374673723196284131942004869421573952574298308139683460008097580328899131194884444325728084235903019779838524895800284887052342111724202976679923283875360314307841887706368948797137020882757358195700762159981237201279925907515135246311815406014037895175016760351127688128482083732744621739776345783231957502529116102566869276322228223490301670501753815519791185058912376545423876592331065157281563020146888164343469244069989091373455428959323698411184108773963218642654513038803635280497516084766185928378239830653241597005813386)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [7405832655303098032839588059269142178905166206703178619396,131243555083042870226712776060232789299758480076414700786730387981774596169973397399954362187014281801,2439314167963033696482458480210975667952327,1644360053834124854685791491456983064058690,2613538737392625454693042822968178226764721,265863855375867962913309200400767261618,40891873363220765341770689896258484,36348613582981044431769426878962613,2177945404801116451705931570015659782314934,2836665593832969147565469073300193905351607,489430664676032717727147068809959347136078561087319875214324319611239971691453,18056804426208970589512275409364290375377080094058535203328627923549743686445404774240245236112319,4679299417081505889429453139607999684798828983329790239496229138649494447859819734731313775045945427742530497,4679299417081505889435421382695334416828894367706659618987229607910344942745265537168858515054649304225520578,4679299417081505889435421018444917124504693570307552089577434612459062620469105302454031689010095828248927171,4679299417081505889435421382739798579096023786749310877230565764526000616856871513760010227313687946007256004,571203542291081249074868433636769046635341035442373801929855440841676510497749529054668756727662186175429,4679299417081505889431940120084930072600936111012283131349862571470419182834788265921758110834600212378524614,571203541823825934336344246655481790023951637177665576366127892149393769209086326084727728240062567128007,563979546506720717335901170555640845630100886913630491803692611347085315652854386147536438476293699275458032351419336,563979546506727437116940385164025499050068149025870198078476673018993124726599929125638228758973822713816141428530121,4559598963465394182907173330580055801352692201108939097814038159155667110769397188729660948192693044490609469605917334477,8807608129782866974004706632576755196337292018029337507248067097034281870678027594553948918927375759493897166,1486422505706690099261426303436771876248527,53119277648382559634873725013498950957840434773470033138798189067157380049,54886124713160943964457022514241869473667918670345652096919795268449999827,10220403277232751025156972304082840751867976051356998679470421822096626362348534236325080347643213182411545556,334986226591504508646749811319785659349,571203541823825934336344291108788548787372286507964039857720016443823819752659114357740838777962492959704,82523071487760126339194430936061566796014962256824131953096720536404750237192100874981492641771879871265081203674,2285681695678124632412100782993700035491853094490065318075123987861372069981722592944543505372,4679299414620782050011747460749031462943236979053458113692981838310541894793258651391878971214263696262011869,1110983392654980002994249762597358372722592054874578001516192902629415644336844222102163108405097924205534,168821191800840131848027118312841203530778204543968,2744207168724452118982367041917144436317154,40288013329350044785635,877113390002290948326907131509970642595721003117718790441850215399,13069553010992042246355860416995210182237063697913593568235,204326633010185297497504427144076838631284962558345778166387597389301368437673885581040278518052547775715137689527512938895332159463709285356,406205100536711702266455423334964913366540759608890719810964181105552409762797,573444380992389790509168388379657317588232077693984906513119127227069782075942916352098079190996969135087,573444380992454978147149053931200141175975079154799550899670727422477402810939277428270009271623547952115,9101173711791161894740791744861214018626383361765197766655177502951696911457518223694439230829773114296572917,8807608129782866974004706632576761528827600125307423754385265853450675003619531740327021011646601579823963126,1075147476780135128662683915109467186594564768568925953508415514775053693968367314096312770162187949382647,44715231907040337173496,55769548245550136129248671264613328731581660618783461575980598369096309754,1211771632513043619163386861156636863874195806499839131789255583790749539317812907407596075876345289710588,10000225169258535616557514233425231948649696523056277251376867118484392311357255436006002443516236714213972989,3980024718443405179380228774662978419039196908067694483937841384688579505842920447]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 34327989753756570314181194672351764854248734805531450586320485462577053156963056264850364166890168224940143296898433827190938286801543141007871057566685431437532375615780488696902273064879467317961461362560990258992723760478389925370279696382399013534230787327537445249263285498861058807847904286477354508804788026249080690427488028164112205743027093745260948139072464823379325420930667198449713303178828219947726874959528839479657558757335277878860971079817557688096321173928266238052276989925598177237186503492755948566210894134173231539764694598937166239008970001085772193986405320893210537530747873073064715911352808603189205803148912059187339516010831465343653740566112740455941487415772891236764522086645917669699663125045435315437777987275178091336724644388050251157303849200926538066059669709168995424459520210936258601703789954303187334669479398280195409623928240562195058250295500753121661291593333274750578277000673591934474032481079637253556127727489309474843290675818329624456768704878687967626375118717189862103599626516775425928669686896260994961364073438806513281929454633350691919411979572941526921895810686193890155439889211943594101280775744328736542998181753231051359089463005800816214595490186845361575528094471212498767532031009449791340199260834251669572698808000404986601649561120278518535070527198513850237447417251943391226003727597469596851486988750370664543373949117151743815013792431728207938549981017336201575612258214473484564770000947744839217423080879601333194896614959804666526080112677951528800083927728659451960717398072525638395136205983733505605205806917573191843423044279740825694280456552868167502357254128410233518121411954891228135608502404768744133820322015124166734531839724403974641844713339787948146256849542485327208346652101122194963033187838179847722053069591993733006240902895205295460432971576307232914670434792407199026822439753210361065897373793126667949342556515485594716413871920212201167303099389879466491809029429617757270816364656495715818781502384161223972043978870822386905702608130572074092896633266675941561887458828297574243264359575005828665690446696882627107238744249084751719013423161186577126012960636653300971814110550084111691208517366522404990267436607094278651926253058421061492487731409841486005801800016909878057177407269499561332005828347688388322321274327354191951232936300683064353642391976630349644575339490583206143369528547070949723961181081403022903186404718534890942968199574545686193176263338867837418766982353622726489628145056606113927937924988137695980954032695683419186801546717189681433638930704907628521350854329809366235180015924145881655402191359021654041176803147233408561437082213010768601033156963592179819047865117067068333122241925391533221997722322068459208708761163770538955294078725796929932860490313079817933735953249009474271428308130930950533770417123686124319396025996864333733254697146904055817695079242695662785695735352707373936174938968444927133764488022254329661532507997368)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [607225935806511196440881055007220058711554589288187576279290190852,38332820824731696246267200152173576021711317633025638029444867493931381603316832332666073656362187397645731994632,42512980422104154377907133038566417,190364379786527528689797573576860951731489330011176,225985959915726991514644381635132922958,136924114464328363683125392005129313372,252563623901301424001135972223662070896,5051103673118429267748898937970,1075147476780135128662683937341544455113907056474498942578206169997627841662198471312421508826277698149492,1075147476780135128662683892838482730758771346584368694021550276918227107069690873154641123782052039695477,299838397850439439918341254,13247208934284346372990160887819479571677420707,1353055303008051119527581020855715185626376378377837755,8544987151900799742930669867241207372462517970774234620771198232204474834249595630398910765997350,3248592836820578433420333686064,571203541823825930855081539897644753149005134354130132139301550800413727814385043496004529860437562465586,1075147203240254600321609754190302048132912374760369742538503968003703599341625575324737381592187208801587,319035490701483668991164022366317583668,7405904491031576252068854645875623870574072389060069170584,571203541823825920906491861960187164800638631584248796474872615780515811346345829406363378809673567280537,297767842709465203822978041957615836570,36348603708474949729382141777059228,1110983392654980002994553319449439327815393824996044927224254720958441669932637719159804287963654615801245,1077387221522312935359979000672706323913912391405716877914909259338087872563779861798556002217503545171360,10544832519685995402361097481243455565282529632310850428321,108524213413721317086845321832059069700108953165244,1005715389772623198135402885713112510540136889732154947028300777932743980774222580570503033468354250218945,45600675622578395651525,75909593931619379415669724196415469890878303403235700079393356001021222676877401515879389276345371135347792616904,43893669991815062738214028346072521,850780496270947030184693009000118460968403774504092543313112047052,210377887072838490646846925,297767842154855974751142071091638738386,2439313498318503022122315621149394200698336,120970133329372788941011891114721451490,2439313498318572349183105111436995283590627,737237267562931157798583020216658718826023009897618297712517094885,551666569950498290076294246718089722946826127016229237202203916678779428951439754289331041990339372125764800697441773,551666569950498290076294246718587349821595675768883117260029000404482218407277052698237157100424335226721642417266168,67342110589660435800328887538950765754151057423222473084494118804270346048059044146018170003083944269772411706874,70000534789107595111294327187318475281554365254265302179881201155191442058199069259461545624932523518,1419779519067348745073665488382083112392690357081178858867782832019951711318396862804666905144173941021017703183012104010232143912447]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 129895038891553631979648968050482009539950811781008093544948864595882128166062461818352525545214405663386056264422598837328380897227515389050757936094159451522704135370458661626380271098182999195312250491771095008089753537855209096913696279090109975274369926575287916545865427148821078837126971489938200715683061098776956869517680706586755497822763531921266926939788230921128172347073079004854323693961303623405098113753529899398441949484281345837708581938867391507135148999407681625706158578408388516834518632358755077500420787931398637237190989395142989588468386271798059934182378858881683873989612274219816349045893520752584786793937895499202208871078623492663044495199636454330842102194934382787125796267058592419776056533862511339153648148905128343055259248584171139273112179760744059846131753604870439925402756833901528686033596806889271651759723446300820627202177233463829022416295674483186516435932928309418202422705316118496211303533785741931557260598038552712641500537773573018319364709536495327711939918016950923151195645690699728369459050723813107703097325725792504487031666187099333364418076884066230292357432406526281579746156102220765392768148213908892844357031197089374768381721142108984617047665759324499829168351854930553322848659427553505614753528388914260887105513913448803052259001367275873718937819380732961023377465954703724723994772541598295644530385880499448957417062310604251752035621054112463307214353636040632710793089310531884623518923215795978418937264334406438398351102643703430681987033034068071184228619383398969398131870307589224139388048615312522647287982224572452931742587195850776115293166428526243016163454559836184751490473339328201054942516416763990328295134156999866582206341868754149943877970930811575486599152830896610656162132390253354826885921571862846252284387394089010695204329179095049277031934995010988850834273245666558168596160129832892105276169436138494549967606986286975503821574737238320749904908847487743424389236817034956921016448316976904250347515144900376456966807868232658435968647287167589044780618431237401201264411168730936981536073953175300438093918554306742812295888930378487155726824678721826829182981223967195452239253557919471036820789156096208051273436073205269180287377119387233249236902385743140330379247437568939120880188108064361482169031990740605189948657562246885924794348539126927384001284274526624056385115334746239703767983366987489961969266592634422894231254746998646674090061918154438000650633804995292898370221459843376642415440422497850591379325825235314573036393496219315016650893163353785451474615272876563931196034325234984712141183921102122989190054585212052860799336710241982128988416482494209510659916158227260391454401242239276677045542387052644644432408688655521883057991183184730450899856774944688497889347992574632595210404617440769433506612717019574286241153680545883475981511072300615072322989561104644432077997061144319387874022958327826273552308)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [69726994851541251324823802509819745772866102991286366830912680434458046135953150778175244836820033121,131243555083042870226712783297238366632020694049601263829724628811148637772508649866053362681584885380,319035490642062547105465872527131680389,135618089923703613646759004219776384495484713672958683291276132651097388678745894812522132577693802119,8807605888944432684214117220198432254752103802071276113642911229690703793460747848586623885920451912576605832,271180037053621070811828468729099591420,69726994851541250110655744868186909765702957957061620663436598606019996502237060620682034877391019782,312388539099347892856147118337947279111,22068687843956943137421666868928265,230707052368221445368976378040576351180429495620792668630176458328764552847135,350923493178663382704348382329758359332,225985960004859883121437423467369733926,106874228760026837817684565938530886281237929365774887194795816,107677697782156332955455546982673157297491663838976164132888362,1388517564179132978743125178870375623892816,389021740119251909097355584422780756437910685589537949261110975566237967589202,117294695086869232311560892440361669062061644160857,1662422290758760536629842081533164838461191258353531094034010026053293504274691443587631816538,571203541823825910959723495409215560657531380153521427460449727554580823301928377782448654387125940232028,47371563053654512607071,2941594590952405942802891415394,41378651200962698039232371055107939,5239117005438442422299541380967,338973829469033928835085290077565067112,960866085833865469567835760890771610971916631667744617,960866085833865469567835760890771610971916634083663730,495763044205707625575492484693906467806411632769516780173606072708714086539124,9048371550537812656773343041607273114886693831492554039166,334986226650931677965469249056102162376,2550371931711898486229430370194451577074126360962100469708,312389269266093624316066273632409296845,571203541823825910959723495409215560657531380153521427458257341185220925835152908320121910312404716199886,763324774875255236751446642925417176657586163886366691,130338511802337739534201673105928611757751412140370142709157690508013205408324002855321940921572103371717364860303838753763352094847028490786859151241753282500900201061672424926608377342337023]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 186232574393438264554389283700699339100431791361880440600461600565043249442729447342226630272801871641820106852079093179569191465366550423880340170617818621097265174209675442722521026124297547892738896712888641471143384134037477911699052635937304509411240385621155416235299446111104779506257015242131822170998588486152004432185938702276846530979592996748450936996532548815123770789270969939897288505411196189816135478071796065130267976618157971505747294375882044270575803348422354774450157340870599917450957108933936849290776901201402318550857134117050902043143578412312703244025582032005104421745483103326195137805192184148350268121575304254396410221318051516756143303366515179293178913823151317195994720886727253599697434298968873083362729215397860182987870298677720326141766946624495424667284813122549285902825790055716778946474832448639307926308195756175806435885361327230542652561755061854683355978572972719746791161735448407717736505550337485086322045354693055634474015332914251151095477495990839705211945118699224898010344147180064334875601422512899007238217167608555215707730518794166611673624363898366392417909053756457143800681159837584453764251841413454543300568606614342287069147193771547822114191447674609980954771471253145678496154714527582122884421120160559633628948918598492626387252309699394191716163586077808169830866885856770487158661263745297684397979059827310592843183516512930502352899452474802475348791576695047849540029824859928838769861060111853699645007407293062783835334241399289580359177492850354733595783106295113952873766096894776207646953473863354488569168706397528508279909511988661028341426745056363576195136932518282436425662021943769984751245617857708597610607069046623329922927551496014020289274762865407251542159810317550640846743679445251983149707998497733474455541435594578403141949406785329453146311051636937401920638580941255239537540209803923554548599434709372868679027582450399373320205805966542894935638346453607361927281514921269164228691229687561487049018650161969341882040083893516706909635997047926867920383932668147669643642142938537195096398442843631473170872294870474718995563425453851706045484802536048347437004919809087729047907447992370464546571286388154908691307676803267128230003524820364531702270984307888212876447854269229049798307261112884856321520746562211052758700803166708881596361858891000133185553471684166185723909285735192753055815937340183343659070429791359177639740582480840820574061321821214787027538871711172669215047201718828999509828214517150003194176917122738284630163670435444784358157393139789958872208834284908105406782020446507704802437079233083405832976273685837138727345374642407901348083144311765289814905631181789011456407910097032203405421843698516152717381543741897669548303870825353247042036838423877272850283547498046880305780593967740096351430011259526201043016861838054725219485877834380245187023569674451232186016968690223896649729341559181261166626397041069822)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [69726994851541248896450621998195258869327561053896658625275554343899038679384521169582505202106343488,14767317607102232275014376622137412,3169321147220955386635753922629,353584789212722551824556191695307350094,591068425766741919880431852404028608978879457160561918022735899121695059861846613948147965373063954406001423180472400,169496124042937528070308565444673871961,960878143445729380553574118853192338967012184137244774,1110983392654980002994553319449437340112445949313674146014566385175111364013253734088476401156678161604711,169496124042937527775160660264784175209,39025881766491910105069208336801900,33103031854804450847416890883317872,33103031852386599208192030580416626,3773490297352181487535102894196,36348613544294532688310568200708213,674797688934086909901475185445679412876854915724054266832081248218434217208935833970240852600837647953584782651269240,354249403002612062446896464730129768570,47375868976515513852028,13631047040878708231298012071338111,26123742508572972949634,36348613619248819002176310619414664,4679299417081505889435421382524883936907488873906807779785585976340925188502834633621635208924850014669349001,47488005385650867809735789114108979057361981967818958228046215061537300618,135618056532604915489566502223539415216483329118628578891081669567174821460374470944577137691486396555,25111423198109535113332885581654124277511383157483258131882138,4496472679249391230081975820448,49585583561610315218073171793818959151188489582743969913871285385853411489,111663590108855151976064366860700852386,4437068485128946540528741949604,135891462873202791980113034241894540425276542398171636489019868945077491360437460749954071732265951397,3169277632975053034082530238630,1110983392654980002994553319449437119189141593386580502443184837334014171832343097807448021161582732583079,135618056532604915793123354302285881766021841121129505883016374165702316959250176229489894176294772904,135618056532604915793123354304494508018253450585554286952899998593200417253871528585756696248177991849,117293223368391780953104951280168974951529421316266,36348603679460730058631039705063596,40891873363216485354799449295823022,7339766774710519918403699304812224349684251237635026914411644593429667497710101763369174529666175968370827439,29856974723800044570442618154557617,1075147476780135128662683915109467076166623219919905354552321718342646454750623759370127887561800368595122,25962128094038233131441308874842291,10794834846150292915297037800674564365531324596,279013817936219498615447124066745743573391268055986399384521686361306916810360618840760502,4549891071638355204385110300131858758770991288,904041075565377960457623858139114094403446387335504057,877113390002290948326907131509970642595731883597741338885206679739,18291173565420422809526837962466548716592939578350406926796696961650997265779056550674567795581116,105258708695825956097131514980273238888610954925605628286410941,106874228849822230102756094723715308847542575178617524737876159,791538918739162685974868687179129769860099057698989332011204485312,673062590612035850939710906035000533501342075373371581850104635585,2060145019929749903983484870850,54886124713158935022182483584090200484928654239366856629216570180578582723,1617136797513395282441248437478981676146884,2009142086154061569830041111404025210839237,4697656369089957557399391200115911202778801458481148780021611229150252705276373690504130087951398970424041670,10740686668263284763064780324641215669721571136286586052808,28337225423931683938506,31584536980831462465740,1043089251941015593619466401700759779024658057476719511315758373261403305067698273410169446605,329669233399483760923632574006180618446,4575734694490635975088954450128,115656466502024082693418437148129403091,36348465030176330186134239155101912,2204275849756679474721829593684261375930445435401541702464232997096707525933638980092893602010,6052927675637791298908132948744675575250927968489168439638252648669405,1287202962679106736687261877935975113250463131167531230,169494825671578593257159441700657471712,32291636445128713828308099138691297,2539987491078707044569794517610937574905469353256664568205843388026802854767691871442057790755320882862190668915703791928134667968739,131243588474137588948081528982884401803043803646951373714053243934197764517480701905662675506585739493,54886124713156122831550202516440665810272246500769896188780609178377658598,44542310872472918786137769783337191,131243555083031928994006027570088742286280355071624207153405387646680729131378075416082866405684879592,63579335717406743266675053165328803386976068804841,314022468379702103178185639304718257982242599066509835026422945035266850555541881630574335592775038468952368965853435,39025891686938661836466681323135231,196739374175603487404589658599481155841,33103031856012343342865699922682115,7339766774710052663067078861809676548146630164312045381275785974601401792849948305122065027856469404896731397,285804709201811064316636008327815831814,10544766665516559157120368643434812181052522012814837555466,904041075565377960457137248679353457847251190360088846,719027789233983730842976164776852738876766909322593923450409337925339786819048620437835534145518787731875,1388512247835225678711245106779022087856548,38332820853852205650104746789029706969754586144518600222727075266766780401884801839285487868804006687518094369270,29682728043417133252023845070404443694349567365146630911226107742555463340393354509082368322325737143790745248408530261688724931558959995643475959081256255982722248407305527807]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 157056985859122534734978493696462437798635891153720459040201550903604286763719846198469259290400150435113592229035204069466127464595573076281161959576009172251403360876793230280180598738222599381612828546395699045587617259947004281068654177478261117895519993341401939061825242383088528875449670255925050759951667634848168342488414468184239566092718066487236440524640805462852508625152487780112220482776030120917449814374669247123658570019792572409942516856779806879442209312884183575631043923441389936433418803673480306435641254221560247110767319544405469998654762537743862408492369434730725173138878621087214539461770697444557441651751698825640753675035924799032256743788482772248549866798175557112277008260626094629436481579058314200766387989126126543563006747246959273095779577437660888364212374985070210681353747891030303171285034093530632872860189935903829135305365012602262935768741750048151839602827742111240695370092227847902321390033961160643258786802821032872664909791897971384326308048841079579994888201639808917580344944305777333584494777565389492430433705392043691401713359927519921409564839657385913173294405335886307684082938715899937469515205633466831621653757686314301499903866115177169143421258172399335801415635519498973419371234623010028600408335348472652544446574712177283223229756018946385626857842559715743494306546916299189951359938290111110046759941867538532761344306705799570748274653658586724303017435389080157690464031067571875257125591750957535138772283324653361265482446181609184473376188533634393482385737289345100966093968129707921167990521858741153558473068170789183963121134850987277706691239734990953547627492881703860915647465530235452332314168711821480422017449469806340473099087040642434503129330826883840439976633817755321390118059750056046404696606924625113822539186292029521214821004055919569056881352165534696760828867442991320700273585786393646008638460249600915738833745907127029489269746944399531063358216828154889655975075674965239309509131816643155970143730147360467854377652581741200937028365638858191038135592090109984928976379428003111899271520713576298739621359640530074224454179782991860142464036818428036933276551934438913597285906912710232860123431378187570805993332291242309245949931299463714434957745609352603920541845237771041585160567813070595045954159412345129724715856448108467501929377488139433558999164771932125496628985152606875852877956537098593094895091825079785441526848476064193221134634986743289802757049226056837803122526648779558956961564895928965254424291721073111867020375213091291599238078233326967018981601532642387631248198892885511053898694448162077556301020915572938069931834384308593031101859542407391129180390154207827620691603921897483840028755535124036737515306886193266729620260776372177590215585487011781689129275640867261432445081627865289440513502286371611948990171247468742982219787121292402201763769540777783023720877731345616143009854633057143288080051394532140599774165055537829047609326700015474520786481417166444131059070963783129040020447776712258201678523795807406259334807531935137195801939838476548178683674496375764690997761302569305815904106556063320140035803854924438260093786565966818357143701250648763904033484)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [571203542291081249072682716218372912895628986543495147625156738765587826417311502941051333287149446472273,69726694506885316142734592112146083877143192136352990007493223569654611411638563044695099461310620283,230704401410114370180199419546476844843474936586028893448009652403952393757309,25962722369331634527283676212896382,61511801206079885200394388142161612933363851347101887112388745888684319360,1213337482574079236050416886912039377805979827977821617514705496154759,15482310321955360673382418769966650996519716947562758406300525279793362096027368956552,334986145461866094040086127722213679753,356905019179506169472387071941473018507,40891863459697646811283146866958992,175391615817084503595565512354429205940541892600472,196739374185455022580409655241545622209,3387302585072822131430645244612,27098388731364037204315770187915973,69726994904505182084642313308967720125999690637968707143726227647629437088543352520773744652680536774,38944752137747086342431839324480256,319035409512424131465748375447444431637,3248480404210452950499029426967,33055370911570540437573909564508083689815343516075491304595319727185036735320725588902506861019479951470544160118144999367453,40891873363221060489675868712215327,126831086290850802873367681565059261430944092999449629721315335121614774302769249862296454,3050580465614672569824460448659,69726994904505182084494094910179879326912226111841193965966639828516853212697946481796159566082319257,271180767448148981820602349378037621658,33103358709663842742498945082860443,4679299418448837973752361463429312971637799073995972662122571500214735486469383974675627395145322707994911645,40242826352383154955397185897145246,1075147203240287192897231105981255483338850601233181824480702093358124522808233582657470038860257024353183,260627489143925995523301118577795140751302390798411811553857026619715567356134797978444706,131243555083042870226712783297238366623792769332324739640547123537970380481704764483938410027131937699,135618056532604916035956965830722938935310506567712940594865070144411938026363008475232924922374857636,1227511368709876028798280829568536892967348568797801914459561440111789941331768538750406756514397135053733,32453915510861569230414072198472615,202932529956693524927166400611903804363175897183079438672079716818554556794950825680839592,6794577987854716311479605154320693656927712817333442678467390161560490,334986226591503298392764623382986367915,507523178268833055947844772471844780921124563161908468628208224316466286830509,36348613611995264102502930590770094,131243555083031928994005995907637093901875330516102510514085568630272256563131139408081860235140604847,34239074626770975269766216101766064,7339766774710052663075533538990912272786890576027851788651734400397885089651562893114541045309491906324472753,1110983119115132067229100554792628553685554192260841212437147855924124572686236435017913153706673754940338,131243555083042870226712781491741589724639911591838265262832241459474018785458470312036867401503548339,36348613544294089822331009730651061,5405888955625195131719443681912425248540620180677269527641336968913847,271182714648602610782129703237834253240,435153122495544997438899225251172216500009028692938016566134543363931284186047,285804384990262908855224656473099805633,11794971749669209403119736159049286204959690201953454007250,131243555091192010114123241054464544537398621111944378300115184679050498063063223850859241496004600787,4003891080327354002995367654581739482996005213362425747249156698776567,2221506862812938601571086908904133238727672,2941483367563356061683125036028,116932976912668682767144548077471391726081430529021,1238660052619079348969489521699459543818900934366142923378649030949752658018172752757519430888763484021759]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 7754895062430591071411019469147746890923330689616913968872044668412409927317873785715958543687263984702372046009409644092852703184043975129542369131060955599424434834627957077008673449545443592144543079857250406626730039684215132526028995805637539264904780009737477983314637388621281554808129623657444490607082564462273751628172111354553625721135319852431689653162130643992260698175383311496418269738170545997068083491553869319121929015494343254757026585452366057612927506490219060774469578973516866533491251988901814851161410914216649033359245839728971658866675428220055176077325063706397305327901405255904931266870408877205380696540569827084219012210298979129210379191605926494158496662827447777582263810319444755062592428660762860923565123843906556075054310987878814136759170095800606301489962545201995374170373956390139345624244516936152851927123160845317723846124342367844788636436671977252101512609953386759148522164656750582640603872950094677445299867299210899322039339989872482352110111522650102522514230557015818383998709654122206844741188622962076075370727039293640395470901844788757774220562735890711636521696690160436429595804474331427761885039644077194384972318254633661090481986734820225450660519532070511588908729895986593262807735853742433082889992898672814763379394750349097717573552264972676840452628791551390757131142204879302252414696273891892100046179812362129592200660729097969773577197546407998971347757668528970593660676210612690511820265811312012542593930944096790753666165937092056613248213885722365225840214657180579899296070789582868088362535378212293482004880337856231151299471594795385692636320238062104725629192912091773281095474576898397054086943271353418405433678157340724220052037870053546792349857243831546543284093486420033140678718667820957439461555149587018891623133594583057053115274103063584582582682223695843390095304840784021722800626385853163299614003112209081545362015803757535330635661257310052665059085288450245209002472473744591353539118530684552261193062153516196330268130603876593716993483910734794408299279578878718163570461853810863066138808656124172147390111921406004094264886411753715874777750975623852207066165844584123691648569920845983518517290405623361507875493538657086158339699346065349519950078018057889401742717451766453272132650258905284436178989379344179740879347397025990558349645352805490715703020393320760578754327833143539524736923440631825859558437676662456679278282225182797834450791478381294000862878373076456817886449002003563367785498958293160193162219737368408923176977826186258985168895792719572594934355308908819325847657990588508865960144257761074834942447547283082935992355128280801194658737094802002035275511338368747936605434918465932069003784157288296786738381796479876093638259016993165773305700215519100352268300291345216979417326668897730344302252887035803029111734717929324215416783677974601217714466429198258798417448467813434096618291124163529343913791839053496940624672415754046188989438328391579375583518290385)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [252563705030939839641123597313348871329,9913353851760318752891671776038797880496881162965203616625964277497154673174482559340887906264234,2901985852442746694258853760808720586089872,81210194753620531223688575189309832237029847836195511574026064048990414892893523596584334213827896831]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1102514354779879269031802643332983428888342439635268078644003621247717096953453740901912321510255073481663323059973671613574953883616885380837545638122613542539759691892071430632733404085192195865198033799618552784785773787712930774805234204417026639646490393924238391024434925625157457941735229044122436149797179653395086682564187263156945103623071397212930510604315803130769269433959584203028539586154976631441573285982630958529407669744655208842798789806928351040206053851197299213657606297729913799607758649927844964170035812816672264614221897862991975152694861045763644981326238568108965102403379268008246706212203240869773980378073402650653404447011400619575696168472026412916955937266396210083595434832816626015651486465818198127648675137842334329958217372970143831687348621072518985718032359271734069592374872839975998649591719005371612027531471444912280027024601283287133709102925691106642546338926863080431676286714021516249978349159100597607114471140043582573823568690424638214650646463204983582268019950421584561232639457923551169776512106640156193869689508420700047009894956622988701405111201622927380359542443037016626661770252500020259718999959086575796472061946134780540779714798942277281772484399023495213533470216752454072048563665160567356752969296669748028708395108971929347847349878526562647827017366298572842030708631847009942345009322740057125833536864205379210545591172242566838606044213680237498336823846994245633056857642728458988454877128532565306736444548008842265349789588207740981644240314921552521714660457197833387574324160981335706001024506078152189417479435303469703616225564425171427935697564381727501750078970060361966354469010048348457863017627408554684462614313719556797774995217339428894290633341037560640800961150064183144006958272742105433105116627178684145738687374420967865530883300557848759870226490594626508442248663091516480230728415528031963680212355687017293857128466367675229626468292616703115587070229588082381771654383756701097634477752438117551677578983410524133125802919994049872344295812366544549646772880744676988168532825453741422094623624710278982527293882949546304097897750806928652957450814405614748536329308735830427466883035720622699647038936595031710597979512973896969187487493079730991529169808100039772997648880439210371247127975099832494151509246354521025023207353278262225534047577625922471057129905572273692261585149628986767032921320660062477520477729193087526405757461045612968645303733817678651593381419437467658339590029392297390367034591124525887027375920605919991459151528327611439662573150670231730665211441424748935125742027615602978428154366115967267519543960986130016913994652242586716646517938940633113910494999133797301550224758083595284389789333676296950274897350201922468972140171006)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [9913353851760318752891671776038797880496807597191834908938728521605275242180801523013763425478145,43242770768774445365753935076435458,364890610667298150696040607894729401859,72302984792024816321087286368350596920814490818430668452585435243604702948534807102031399320048700626409160287758,40242766921589124326005875112584720,773478346415596348220874374218453741342836813335208871803146151456,74557585671487696954135259295048509289007709934438795253531176671320994194633325970148267053275730958799094261288,610775741839184161901811126506737319683733357214425293340961623545549572533481892394929943876403912948484134666348077,32799430912310221409547775268586582656902090798501798904133258952436721220,9913353851760318752924238853451743752469610479854970801205097079793329235214242279515739713021510,204328813881356708714465237254851171642048386774683922818329867058003522273573020111630981834637256368862906831878106897990349744738740053586,24544275313399396565809290807785343151994209604241276404441188519236162691610974375259232986917991772327754316219698248787554,571203542291081249074868218722126858100436419457726685318409108398434635662466568693072160235176851515121,13247867779439390547054783483236503169611704201,9101267782164025507094102531430854272043273724013451200670238113389613761185725011335762253393526443506509713,5003474876996216532568550759976743163908623721276815781504232808702747397812152853985300323308242534187187804039238756307,40988466192353005834806048955718706202129992078046496452250376477410591655430919304616169188765328571312059883767077758150625,610775741820827207433102707381464660089246189676961437533052031648094432462910645775889370708341220164112851469969390,39666354254772508636897737209663946083638511936598178708494301665731069358139922586453334957150311245343965161626288605210613,7428517265093726368928841770332337042337344157810062508245107268126902634820836977371222909143895168653396496450612877175100542581114489041290611446343643801599]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1726979046457353026232354668179615612922009766067013715699543231293693756662028348911018158589488419131849127974496497231195255234433019594298914988934711242991820942476968877440199158384280088409971033521165879828206866496268629786899992247426545971005083073049539228232004629664425993649754901811374540366404319875553050040220569429672036287376519309281950806005464430188845787132696148782998821158654204223532387811126946503990264497389496584388101234654146302226592680459977452307906331195366695768079925286438918165301787703455510504491223543025548067488778926027170938134948705575258754135661911747524801572118667311515548288633365930027493566924604710809460357884658417068838650837490437364197850830994930404598389990934655846322085067492631308413971044206262824420374838226450699779630022704260011199545680260937160464161884839586888746569505500447980713385170352752962213955938343554327142701939103381325825604238219958389472984086059127024763852320374605265759548158791413360532150419430706906724531262454563959589135426907338585614418909054776701930055758373935744296193508879168919003555492171362462830047968943835627416244011895603739868067793668032971114419062832932391166334701869057981775775071368386631886250638352694907985578273248775708093880523896432798087881167374044826714816841895768823642376210050323833903125851559760833073949127173662858804946646895866182824823316011318643856207963774760146377201304590789959369748375693015143837786561792697682804348817044504906189569373096165919542418481094526176217841190669754408686085697825375989089765396831539644602653530034660327838130998512930255231492692374819486530994750843634856675344632074081693566354713973259302531865435992224388463909029648389130819481571003424424117603682615153157210663420804451886137036049142466877737629601742305961540323572450193838728132452715218145067309737204541886774779649922255267316092994015151035376478773796197681648224958674361366447798834810752491847276430153972427805681649641736084438879222173446643577937335208065362127697730573661288906303215920577979671179131920039724701012820053474516336233707765269859878860427808942224386285678949488842380186626493261894946861886190195592487411780727264695599385252573071873230564787832840635012941452734005891163309481852188392890784398415605868752555858795610297384928317088587397073700043129781668046086097385055774164731087299475925512186269407033185105728346829577038138900707312468177745516593700254174276912194141952938573112018228843689009995957991530910012727770213832265785156237863232711458097261504514482490746876451559476439325838381213416592297517311912177653678837977811450047140187734566288030485788801536694662740527219290337184744774903367665527378760071005897447926182807011010791419533969355638070700197666924893702440)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [16554938541577748472847469881995664017969099538349680765656459709636052356264974726901710090479774,1617136797513385371670330787858395001104550,16555109654589660599346683319466377374240356631222700548423129774601281497528046727304614001092776,2674044787859239593324167932073,9913353851760318752891671776038797880496807597191834284501516116612077388451550221580924927191214,665273915421659391784942512239112041276982119687147382338048565903764273817949028616567113492362449496257,5449923915134233737504238353208444988709659030431429584394772396824887408833305374020635431401066170561964399,9913353851760318752891671776038797880496807597191834284501516116612077388452435719352853190519231,9913353851760318752909764842297079228041664106728884812723438331710124164709310081514750571817430,5449923915134233737498270170733167785457651822379938642952383180521640556200682897813437853141995259389127142,5449923915134967991215873607964693614283006034663812312623225816169679935580864343612116822465829666279238143]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 358797504988365842300658849966040241196692172289209344061691685420334560923783952473163391212383839962291791615149900087861007011491844364420354545990237679226639418911632531653760007517900344094073305128216631271448519759630572780972101500283088802437484383113647368388454426041586630147506815451581102607245847651822578865006233563291863864187433624347542393365291339630002688088246693310682476490900472410074994223128499683072364176353047829683966708467051903215065547948862569671605125058242895826442271376609553172400878591487297670632065021335458404777974949569806553052782869065991694371373653917256883133415446179580433895741690541449640881107342491143941404346634057469520219252148590674393315473476928461516030143496564622417904364894111295732872400620479434705110953991967769997229094624922262841077146960198997281574566402014864609843994882753444081007915205029056822375246204040752198427017234557531881020374049033347625624016380369495944421650049942035309286245461409178548573155539225729732065778153174327420202356792906852803175341759274538831081060600908306253671923537583735265371407011169187957209315465627846407979832730912195814023876218364333926936138137022783807694820791693071343526910005618339018401697702892870675262532304971967402102915751314208289081046588119728742445303579461138564722076494940645373273543808347883126561644576692932197383057597700994700927600191839484358167029871290627499530941966304140757000420155695903812600983962884034953110256820851114726681807157050078272093511348601834431725575220113671159495193593015777791562903649869200452572325268823928692599997491790380040746914047944075541688759714517690531106592912495695113728183995565099113630026264921014666166074685294809234843519805221174435890916249703536733269679262416026751555433487846199813457891476805404890107285725334851018748745208054900640629993135969974182957969393960673132360988888767396392172886396706510664079269328716991430670615012602342504317916003056638310299444841988037266789138581087805565058064307736503643325625044687173141718354090490075231907170338786319894778232986814695938658918858601434919899965339943169264511447472483790111059348046781981808069312657645312782154119309578865636557071503051162803511077696982764123637858336970713148981319976534725710217559528234465588710017792046800895716742112666673836126853718208784243027573075709350568571416655626932402892687904094586264488001707044666487422437202219508532135013667281418144502111177217997898190255879220172525220216695470594091505377992061729803406777402073526508893639380318868758300988990588260969524908853837448719220141586723065550439306853095306618415297744120218916366685033851659270140323186364214164522684467684268879242614211279529204230261669)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [353595011656118440685056017081438382742,153394308033383475172298782135956846305981967886734829404648211495838529093485540856882969803334625946,279013817936219498615447124066745743573391268055986400713749682146222789714167679121107611,38332820804573445018272193531021575062403803440046641886368934598131750007246249979746241873089474852865716628125,38332820804573445018272193531021575062403803440031831340943146431717920862220391919706720980093135092621766666910,4679299414620781862582054874392282112109839287113260661736223929653066511501269256978121155534545529109326495,38332820804573445018272193531021575062403803440031831340943146431717787030524617215750853095534598987567253793440,571203541823825910959723495409214125013408116102570343242054674703862626659874086684013931874137657158305,4679299414620781862582054874392282112109839287115068467036015293713051218855153064903540782263321912699628194,394058394784749365567808673194967159625862510606082347456936404725419633252151928718885940142666744846418684202298019,38332820804573445018272193531021575062403803440031831340943146431718322286526324444681658698631883352116813736612,69726994851541248896450621998195083619800795422677043852789877283186355793441660972169669418229541541,571203541823825910959723495409214125013408116102692951872097647662733827168225814465766754715855545805478,38332820804573445018272193531021575062403803440031831340943146431717876260729994858460437908656589795898754706088,4679299414620781862582054874392282112109839287113260661736223929653050174624587062469585231293871152729008809,24957435293889995100336786696595523079534031270041751624962190271342095167979087029729961492302530817229996724537972427434666,38332820804573445018272193531021575062403803440031831340943146431718322291970842153117779578126142296462238788267,4679299414620781862582054874392282112109839287112256251838911895620057541568300980946156495365922709754194604,571203541823825910959723495409214125013408116102570343242054674709307144611738740515657974823713746561709,571203541823825910959723495409214125013408116102570343242054674703862626497575178848139131762595051186862,4679299414620781862582054874392282112109839287113260661736223929653066511501269256978121155534545531525245615,4679299414620781862582054874392282112109839287113260661736223929653061066983398521960287889901597364884449968,3046561925523681042521580407299258188419681551518768508898289241301977937112431018926006189627691888305847628867485936305,571203541823825910959723495409214125013408116102913631229982335658337429140135458988207853149452400437938,571203541823825910959723495409214125013408116102692951872097647662733827168225814465766754715857961724595,24957435293889995100336786696595523079534031270041751625043070111343547087363088208828160012284135254638281365615593023187636,44045426392708423395071100103834025535229390650853376063164856276402904114288302414557998810392129684009855378725914909190837,1310991738580707813458915076162713007224803397186060253069609683666474371701892851177870500337230043319756235268715092111614500160803801818835639,38332820804573445018272193531021575062403803440030185836385825225675765893037834569201738244227501512758418057913,38332820804573445018272193531021575062403803440031831340943146431717920862219727305708828522156683189091626494650,8825953877871619002589398528617839762310195486435648677788438710081080155488973176210397340056774009270938299,297767274722768139061941833841035881148,69726994851541248896450621998195083619800795422677043852789877289832495752554363562122304035517213375,38332820804573445018272193531021575062403803440031832144485788211378570841859302159628581874456127167603652274883,3046561925523681042521580407299258188419681551518768508906517367107198332122623817983439505679687452327747748981203118886,4679299420636255596967981374760218848680635804964011998584762517435299760149572331884275556832277226647038941,314022468434725911711053157449932260887599702587495108717752104190738363522317222281268102541544756580215545516895207,2923872924840597328651607569360796778834920,4679299414620781862582054874392293872906497066217647337578614908155555947927013170811209225866127665185008626,38332820853852205650104744799433122975369256662776845906764325561835050771385650854213162521695989987217544162295,38332820853848377894456409353551623912106191983530774076618452139231286691938670203261516780000478101744451169273,6470992810077022852087839749845070858805410065762180353700623230184447]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 28430696654116497953443011416231935196475465611024451450938124397777647860231812240599959833152262054822945274723220188721736804777167406685392910218627196935921322425542857373357231654749444691691694631567362681497913986978675701841991432379115014278579972677464838444793573094873938319177287951043859196170239459370756817073063230948662003185309471173618464990119805785738738898768566145496112324389047977857681485170128237575309490912934241915763382444430301879258171276098435456318385229067860345820185183612134070827731075693498298122006546771170750129972480161547655210445678397662903335518550403211491990350730624758210102219088852810447842828792442553847641609774092590739774156968538726743385784708312845005799887211541251897825518356913951189776305113951039170449181162701065329418890153264240108007827483766356051256031120404040373544750750686905364568179562672861777774564061983804395754328757499943492112975448868021709336754331887214725740433970098542866854689490622719799769670942052531532363467095373246524220753090495338963306505169186346074383834726180735833880970454113308958698244573484389496010676369396295487879547482437446961804710400265448593882207753699475139123495680183269727115338541929110316683915825057649829718463443591246033695952625461287168229175693679806650761118395586785171207652090075256180200477470789566182724178558489217019761028640199165509183209811086964311013573934929776175868717761855226534799715000264723984219688774049062084556830065972923933393628197519152062691976292867646608815840845440967243175054132594413590283988375432629604213782973266777026182079586400547285287319580119803687616909419656791059062933674187883226292821276019852834328270625174098242265884558201629761298770593222268116901206051124229885769466314555748038724126808925857269026981932246234692401472440585260325462259339500627364541122980717079704367507311059662601322258653750759486181165076641576701109388428347230366547511467851583974957774113662135598149030961938055596397263321928045672435548831460335481043308084620327407850671357622193049170321862936080086695925331665321697920335805065854736681314924647195315341084215913829783142496375784107526726898971348205822215322666137120567479800972603536208778414034022201361396379908701061360366427461737211135723535388325923640962776917223808088854183104090851199516154675445735075365060891275427060489335678162356114008903516539072527415374787539677592463321467311589601952589484196866974192501261651972035359048276732249503640209822563122163016254204834962196110067789420380528563434880331296882574989758309718395680304339869144092477993361163639890592241199041631671026862422397878084397206765499703490904226418381490988435277682145011180367602210497414933854308517279065375329469384853275511435681127783136760692759782052563144496035884173950367220990467155651670908447933672018601760860916503409812874223354343624860119708510004322618654341370872372017237757)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [307070978079091239923785688444530699303,3169277632975053031883506986025,53991661615960977907455322547902996935040770445427389035386228904946870614759682374451168392561931977251992792594464414149225068061554682497291395098775972074335292,8511596051213531359430007568139069686197212042711993836655994912377290266312804505400963405818941,571203541823825910959723495409214125013408116102913631229982335658331447614154426866779786017677917662274,7339766774710052663075533538990912272786890561217306289357658821186235296211807647540000510757917819811245123,8511596051213531507648406355979847383508661859992873616142162915773925354276984939048099960171608,4679299414620781862582054874392282112109839287113260661736223929653066511501269256964822528688829452985150560,659898554153466202602471152574541729461480188448302942943315766383,8511596051213531507648406355979847383508661859992873616142162915773925354276984939048099960171632,8511596051213531359430007568139069686197212042711994461093207317370488120042055806833801904106609,60127369418424751415975880338430277391938374789662555964992572989128780776538043493862920477574192192454276525170,40888108580341509612962660283783171266428788308462249956462971290105658624348158488964447229556174429913606106227,7339766774710519918403699304812224349684251222823276088966771839235992955461048702397829022832173801474731124,40888108580341509612962660283783171266428788308462249956462971290105658624348158489053584957456649835807590427765,7339766774710052663082496003592246404275199142121666920979177227353909603178335043721930120131675092846488694,895967623865973225473937500438506641079471733182305804894534970026241232145956265211329263361399246138487,492563410275735563599674423957123792288002952552731230785996709871578432792467049206848587519574085411340184350469241,492563410275735563599674423957123792288002952552758197314682089796197268427430799066924244594940088518140741355154554,60127369418424751415971807261427682543822431372268924144700607915383494685507057618549537701732601112348474846331,40888108580341509612962660283783171266428788308462249956462971289740283215015432921801565540818374992272501615740,40888108580341509612962660283783171266428788308462249956462971289740283215015432921801548614676146610769095666813,40888108580341509612962660283783171266428788308462249956462971289740283215015432921801554659748074641270268603518,4697656369089957557399391200115911202778801458478336491318598665273340847498889181846374865734038012108582015,40888108580341509612962660283783171266428788308462249956462971288644023073652383902332142584568121624273182895232,7339766774710052663067078861809676548146630149501499881981710395389751999410193059547524493304895318383504513,40891863459700450932555125316398210,60127369418424751415975881830703587921258260929039105214969877392037549988145470825439165991819933395593487035523,60127369418424751415845510035944870282417194184716287033194171564148238023193329134207528289665947830218391661701,285804709201811064169026026941120457862,5659072544369420592221826398578781776776686492208064626161893203953370417201020194861705998184648696596367121384493657224,160033171213465309260121469258143677639746508445563995736036338338192672326891217184798645060697026772431181063075572767531066903164430167179,4679299418448537592411374893788098103824351640763720334990605710914749030161620390782920311880010625986964621,15482428925624688723414213276142647254179677694206855885187622992745049514865949682831,18290432084323762113425623787164690825214086192770451819589499910967306699658543338821813313219728,492563410275735563599674423957123792288002952552731229140492152550372390637497866649498082536838219777760321001860242,4679299414620781862582054874392282112109839287113260661736223929653066512831146329488061916482931585458482379,37159741609703309695206128017845546,2814864261346811340001456716493312160279851,343611360027686931152521571837562432812,4679299420635788317194386514551889677271111546386989937343984749540967523507364229499879645011171277023587630,388075961733464935182216498,8511596051213531507648406356060730516327033721580323031326294276379654680853816291656779427851575,571203542291081249075293177542301236334700051749844330079237134894477291020441511747232049987190708612409,10714348990230660033789804915852379923472821793075579697668869124538607639348541729272374208081244,38483200975581104387685323539949711945352826137040374311055907646870987621208672256703232348854558405788212243805,4697656369089490281699868717602070621132930286416886487665093232268888967108974317128757496525774014512213342,38483200975587119394058444484311049746200453992860299751605599262333253635001252101938744269181061601752246234463,4679299420635788317194386575260292559325145012620174525578950582116181243886724268619017449351930189686353248,492563410275784838531382518782175450418039338235665070641932339368047026710742120685686953944576217007379425376972129,4697656369089490281699868596118568613624169225386540423830157332194978015182845274003754319455698226514079074,571203542558136666567694466518046746176489923736869008048712743885449422038077948135791224179919836786019,4679299418448537592411374893721401860423657512199743447625601475991265518994211425896192743491452663314361700,571203542558079628563767825789775477222227853429214359052822885557991905774115380888742536773669732068709,8511596051213531507657453165266463400674630438845930309093935897378105629029215332093198180920678,571203542558079628563767885075325166728119910297558683501031706432224054582084169091025548825192107715943,4697656369089490281699868535417576425281323995660464378635747525722373573822086230983141800491445754148269416,4679299418448537592411374893780687410113096001097327862663891942688941874859293129255344740811358907131866473,38483200975581104387685323042626475535566183981658126164235067546414836823860954816239255455695061393254836710762,38483200975587119394058444484614599171304435348427972783089814647522232312882167503130438483488141902755857018219,4697656369089490281699868353292367779119183157040909887971158027474101883237995657909094576610447360744598892,38332820853852205650104754747233643552026366382197558891446149964112775273602692962926310192919155744927010368877,4697656369089490281699868353292367779119183157040909887971158027474101883237995657909094576610447360744598894,74558026023221966613972750545783678844993894026134036230469541800167569078541006749722294727831877006565260242291,18324426140696832017220606849039038639104903701459616202279581890449457733010353792365253175815541,5084199737341459843590441406357400732898208923206927689288610702974560779783397556811199302639793676603691829659707747709,435153122495546637118036401834482233629055899545600591926407038857366821678588,5890275649404327467736997895590806595993573848844318962764777216384365914300129137677847051579408706298818047]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3381224000176392477862173754816093968308285087147126327222118839924653863486039447601149079036946479327750413476644527939527007260274586949560301356600010393239292493052899024270151200848492862593147250389206250414119542685505846451456195977969145132258333401007304324035168518846615844465162960861199263346065580018997631487530434656657851155480948945790781042924969410503909809834927301616925785461822265547475528108819983148902978983065213618627750914423519556050228348607515862533294296530414206346012740849158466171180360966249021627305626157932455293693211006048465840477009852825414862354628338183604573533828270947244060610483694933511359259434472837270612612498510385731860723942956031515960771298003917130423483379773583019965053676011050487298673011910764322808178489846388526164209500655937613629996639624612452995567415081205348333212908367198041555442469047437284136546344058175260258984321217386084075387826659575126679189505207724537018686370702055825428443933811106424225057296819145860784182165444025962838561788459459237792250845254969073923781656526933587360890988755200765170290885582140916344227490984389154065773537042351214854709634712683238980964449049664544034537359287727338003899650360174925317084471146386542243323118679622986532860889239133057224964542792855114888801911009294700267784924467647120111360215042851706298728972132524662155021820603757896011296729167187061259019766698433809787048402255896859097247910091775134170439883745804965497172321734044033909879191513206153118338009608347657512822430783083077255932464970558582265850945461487224498729804168250387877337401273799267487759567174249281964601810805710478212837650002108086343673040277253478305435850804172070987135037367859336374570027671735487005700137627250659736880090992504160938729655964902836116442655558596582804264904656927136260732558581911910400666618940572139674846794652993171641872049363275821326653262749315299020730013881970822706974277007963203210794521441289593984631545147372981929821655015371495425971619462880293892154061486292349313907225955723820263624150004405686060936963284159244966034976053392677278931706765854963621642624136166350882167458054657551022684605195330473739433223088027308917971190933338462656055672518678402098887766345124848625662797343316632446911526695471506254468330145145220709339337417539006442473558577945460469549050834582298841787801936983706583878391899661924820325089431184263327051318370802822696984705514348976817231697935687793912800812759476120864975282388943664834797947966693750207992179585546068306443130313510230042719985968198581605254529291123360870830231006572865852716485939793877653870969030425907258471463595587763015617298804995741955940342775293864877133039139788969267925702223461807652787482941395725831371012598260531896624106101058758377386164719501888281822548048971589700823015100017475313710142163663525618728524118195158733004820420027678415214708970433766848121757959492933213542241584909402307839791028208776669033296659263301139442407548568481284732857403674568462397447019956132070070464998143019860439525779655364785936024081070367967340)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [449627133650211161545982774960568222110714648683490961821226098903613029756423,1307903929471516117405982045392136221127053441537546273587848720647633030471104788554630410055,4679299414620781862582054874392282112109839287113260661736223929653115513491982944626800642426401760080932680,397747367876048603838525274,26694136973138362909997292354875229,405140209027485312846262153223132551104882919398439328520627558434859343616280885787175741019520654157348911882284900,10981347369720773794107275695381855285343016367907211197696959135621234027599630356526231615287141,6037059560827692044470640319930502042301572459607018488020580995330718006488179338233685030023899612463607733,153399415575183298411784891510585447867086458686098107520439982679996287543508133817473928176154980279,736945747171349126522355706397127327775907248276482536534703414785275742029612583682105663147575020204027,89959197652752578921178584097780317698442525559768356204339502452925949962999857105832626048496414719]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 20926578723003098299582687904443689676003232021871248669434346482508779592996121477129497596089277572814057356027072105456089905583317907324008575105479854042563000475835823987199887058663011548667915899376247222110674918797706239930599499687373409680673337777616728779499162470116742655652000742667120267418382750072055656293080555667049225981721726566115304494822381773416351319732962344873414182533661313679173539954525642551531642128439529300625001205316690312508024372851150226969286186202220042047665398123986850266452495706320361082661126585597146841636734015724131752942023961850497922702583516015712735930908886147479778691028196308614623484090563493149414125569393716887327093381673447067891419677854607334116465580792507489605553421532686770438840977339345539668517421651429436831337415977428432665011163061403435290248165663544349226111935979908793361102135630523975666558965063221114125119050145865383678258827575262174003498811471124059752260430705819980038470909223122434133177129191248584964227016727343277643052370481176185878224930614776232211507303511173318654846351361915338117702636423826932246998310812796838986865097453467821824666442016734723524482308894006530193428315161743578660446638529156539065886446099886415552617726397700769070529139767982752044834051057273052421783615941150452446890573901440839450047068473243411863511492689140865243452906500795334229589064820089618569489662762833824962982051019428436987224427423129400211195170558435033581371066901344743014295965942147185340028771731832932780538406404411661512482319077364415563232369913213435756750209508606257949062040912739579174565581518434894389657962003932830560970808624174112747393890370805983071451976994202579334556791724735369696899315616653944902527109821709137850660767329639260103069425948536652088947758788311490191508481220736026377455529451542403302151191268687751151646896060597578683770821136446084851301434442020602304512043029544781684727517901047425449443453472223126988330032407967593362270704754661222347944814665148935003367874353688609551474389414319685168036270410446369136040438910044712558189545776568365366268834249821044724347303184665396053693425016678507210630234856426575649998120509210809698364411748013116786432257922802026059110198821280250045824446930199043124561543885445587003984381800157750018236214777600446582429785521329087827506929012734566672473885437155728699072197543321969931748760294270455650671978531368274355186460731862464956006127717869748833354896176792299948717950730212839357812631576229819085569930291289806650074634585850041670309794405647547770507923318112387469546361523769122989351047315986527726181476844901058138231616043379812915662513380746650454765529855374183741533352681173387875770777657497199903407771816729790507517615102121959272896)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [913926871133784830527363307975216969199601610257167529640360328884585057941416773327601988330283602817031,40242836255903469112285819234070597,736963518717084956963904769826110440495683788800149710474309774727608241344816089550668104938126649176575]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 10202098207564172525878667983851075859695212851739576267782011109598379513392722002835469180967960685438688406169067617847993290911403098005376464305370592637941340870047200216452555812196106170568978110023466645677966974393003457445099660963856781185302537592696482189196583393909638746797307758258696933547899597508575779884551121983760409040604814127907356713272604068775499813071116129918522638244153480927594285767093745116453490690129595449795058673094497685933635692016981213656555597400928800646948805748362840812043668513474826514097769493343643474134050631614262754781210442670139489324076814797153015915181065347012419153041991748901935455232311755782965737568535912562135951504048114781285696694599728201231406891413872801733909179141879884148441408868353024682947235806060707951435838537360651276206429546327266322758545909847283106355866003543734823944952031468010359144302396722308118533196732620375886503493557402990740796848019095801724381648897447615541584632952398599140808192316085816498220606262425348587921339472173770551977891792434897097709010226350547943245345336789538531442494236680455978997410073182011857430188760746834657367834571537483141572914366132491033135189927955305007261677630118769676049851520997592495294369557614018582815095404006932181368264813585348539530871587656914121065261336885889526977745087350753873364679148358184693345356113841270031453983417146740251113780615784158048074118571231727640714984194345946422381739126795970175987450134196815567466467790468619064107589948591264515255674828563380130261686170301738540392306363723929018196677458712433970521772672897101025189925464524456354781881311711080388288415702308723524191902046440667157773482720860163855675167244943629097465353259702446517107974307014847916064764242484523014281253771187758798095517525329844003915850362691772876671968258228264968535448999315426276906861079056357849833834043743252384133308829731450136060462148641292583888364699195710352449749299066274400559163157969840036015230914373991956979244293819350471783349671478662724527461760001742610009082857741686702372052631873943359121058540433604779236215999557999263914477593214290988749840015933645060291866130483698086191728153000205219647191590710282714982031021985039990774742820618015829837755818951700218375034233378769775722216449599453256198492945131609613949491686570016162691282282471962253614137786828928704144318314080433513776529514551174946359764997890051136953527572800959120260955213738200208308662251594445162160500771782036270763794119754685896316252853533075471269517532217010237478971216215441446154944003762331702094498092741580319588121944171991679164020743501491369744489778452978453074992889557775172231338178525774778403931073808448446307674957831688482312298668331793474325218889023783811759232263370035903802791592291051290605)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [69726994908579254037459499355728443636122714038871934758530559741327016731738768668882135353901265414,60127369418424751415971807261427682539299081922713376294323609222625970072095697712512266026409234111849765646859,3564774379483410249331493144046826219809912342890272290237479318505511015676392225,492563410275735563599641049160682478142089586932073281249827452675898487773681846828207607737711523945139939137663778,27098388731364037204315770993226531,69726994908579254037311285481504611502818446960071643930478264426893786035681459224059722005559227189,74556815046991010523716090899526524160083992988122793844433646537799572587574783047892806283883748144273005065015,1039000258894790587557581831856735681939629270219563496362952444883369109647356057078154933048,38332820804573445018272193531021575062403803440023603215064366248919912864727139234423139382037987453944480248633,4679299414620781862582054874392282112109839287113260661736228314470297840641175758545136565477086874109588283,4679299414620781862582054874392282112109839287113260661736228314291875543505314166849922777407888060936467261,571203541823825910959723495409214125013408116102570343242054674758309135082017668118736631407270701413182,38332820804573445018272193531021575065117901427880775042867388293722040156326100832783567156304445658337212740415,571203541823825910959723495409214125013408116102913631229982335658337429870411157952891322454298777989952,79967857157698094525043617414357739390199349264517590227347792014675419135869243057408652136183237274300682711873,9633265390700124174676407483764174365470586362622883290041115180099769047844587751226959006083681149398397762,9486481479276759597933314946464840801259606203316113298121909494379005983774924723510477818684633105458901827,4679299414620781862582054874392282112109839287115068467036015293713100220845866772366516518728342965196010308,38332820804573445018272193531021575065117901427880777453470682962415537179822604743277593817588438352404299232069,38332820804573445018272193531021575062403803440028540532769379202172907558918201536886971233015384304145638994758,38332820804573445018272193531021575062403803440031831340943179360812337524313701401523574073974925165298505069383,4679299414620781862582054874392282112109839287113260661736227218344069842463986957219033251077069104339858248,571203541823825910959723495409214125053851327715527639431765501107603909346577951668879324300404708193099,9780049302123488751419500021063507929681566521929653281960320865820532111914250778943440193608838780339467084,398983645559298675469343553207485111351494763916902679344518354739603651789457249825215544602691107153779422927106893,4679299414620781862582054874392282112109839287112256251838911895620106547546698685678279611866311857147065166,5376638963953664965218640149393801945218431475934250007710553744678088876388560849680087847081123548436948904464967906127,38332820804573445018272193531021575062403803440023603215064366248919823634521761429454272903999354795518270223184,314022468031065661589685809406128742911211957780713802398339104928837809937392876488200900839113531019878382103016273,172635677491536963655206902056270352994463640370191975871421018475859444981736913942833187551265281951368022297676002076198548306,2572472058110489899742706150655006661928648358139607482732107812243050157856013574063538735848341735174644329209584005971,1191613929833443381265455743884410551044335205324256238591575578947935896137460157872372353710119138210644,571203541823825910959723495409214125013408116102913631229982335658337429302473968816376683156478971982679,12316339267171342595586071195479544009424850184843068650691937925412074579954770840356755395949400,571203541823825910959723495409214125013408116102913631229982335658330783000156534408843334114148582798175,13384332785131797636801675114822601414271058955558445563887380944421231219102850975302063963091828,898207642148088596028645634009222039743186573558856643912675960252784029333727318288032271110935706448786,4679299414620781862582054874392282112109839287113260661736223929653066511501512685511073010170645579615548308,60277694500676745651094278582435249790430397563934062359380034049307250729724126720860083682620772614305581478897,60277676143726104665030192650101004873854323421434637355028124519231803146509520530823188879351731733641075733503]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 187184847812829092644993724374186979328931225698786646499145627068682745139714367966204778748880047163115822948556531356651239446780051321045325532763803138769424751879219014255510469498626241051018985544374406213064720223919666466848034758049328024107717702210534630246768654263679676824952330024978062553838841514552175158709495074482041766273795841206892007284524005794178489360022082277091945822773777294309106486763120146485757061137438643028494317562142383824036850161135449649646629339666888812359110407771817494785487830346333605349323691148896582738754180465192257370426922414473987876495604504516717991263319253563165848789523717446803633938952689969446830689584294378366990089101636862460235141541944311039992977285371966592068586161884096460348877063439477659339781364856809235811607273580938853851455160324928063733198870399985480087624739962047526291429215985629305333495186642971664395962339175406684474321053505558149344784872488469494342413138994586255702716291761941377560998364860029869629072711702322112354581864272187247781033933162546083155268293508812633838700915589802551193094545247510021101278022733112933893333673547371806149875035876014053871701056066013141756028315153626729997789846511262718772693306485568151229225846058269620859100989787996696834376087655936529229617860497148710412436556609991308862495753136910724181491507248228732324405920663600832093799264486080034656752877534814750329148836788107003745484262448073141119758458718342406703171165407563105339304067177759825374964611575794516285037235786615959614369861707164966748171971483523359006264575354182689033995572806064072222393889465303014279382397927148981653708206738490342721847971967618243315866175656816680002162674679501566670999493047972260076020610537987925750930304166533691994811260356107413714367535915678446494297275842012969718399737495804317780860401718024853964362833339131764102231533787932431908553635912337866996342726978428382964495030966000007199709653530996037632114995554107560469979631205190410406454443322941400044439305539430290025585984791117906066137705090431531165873883958985432768607528777071003394679868589877880705194981029957419551747228647038198607570232131676401804504945220034397127169803175181703169835056879520958885049738697835306086169111991663797043729774000346584290951744396666906072685632481469066263308560844385162444288150136930673894301028061671770412992938212855189693382396085164422929429242910937770194427039749456741429646864491912576169941345177691144465292107439692307677863198785938057005253708187505443619225569981016440396617674390006261406378824472864867239692373601157443512828079823687101602851119709844851597913841969352986100590883297113889745918612186237231675722883643937467221442604895300700750139699552127229202425933532178020687675770366269533518213083275710461060933492688983243323132920437831822841928394490874016962550310299998916900764813782069416879595502087290136224782330305982440869514417043711108719207124456572112)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6770979117944514928186103006427169863356473256140868790904592236205854661660821307849561548567108704895349886,4679299418448537592411374650947075881897029539323873439010186354511284869625579238207843809140468535038948483,571203541823825910959723495409214125013408116102692951872097647662733827168225814465766754715855277372562,3307908780684068545184770798739,571203542291081249073654124775947453456925895972220618206450110188843853604306703368445480072321846850708,4679299418448537592418833831589614288347957811847708444441106203610452266349205086746516976370783331559781527,349989392016407971407194271643799416521016505331658222494772123259744785563054725340911370089313520033262930192051440408936428703,38332820804573446186422705328619724506211671913147436643042318506910648751916564170259333512639901257334471636266,38332820804573446186422705328619724506211671940113965328422243125746283715666424245916408878643008057891476321579,314022468031065671159174802052052783154886016864724403374799979998890773307143739560817189489463437532955760169956652,38332820804573446186422705328619687450932981154091217626629839368368748469786076972550290360001262056494967403822,571203542291081249072439845546139135243257484776493006487553197839751977897316573769652879771604499936559,38332820804573446186422705328619687450932981154091217626629839368368748469786076972550290360001262056493356791088,38332820853848377894517530380277854542597354846987292578671814975504567026988043008625758514771497296575498138929,4679299414620781862582054874392293872906497066217647190450057307588505820329137985493376936321409892577555762,4679299414620781862582054874392293872906497066217647190450057672963915153054705237512793574596253427666367795,314022468031065671159174802052052783154886016864697428616382077482981837588036569140200452214947480962601504846492980,4679299414620782001103983620654638481608670652158876177772282501151840116169437802858177665539904802652271925,4679299414620781862582054874392293872906497066217647190450057307588505820329137985476450794093028389171606839,314022468031065671160209432997279933869289891448168539652878673386175848715154487813256546088562024043111569795691832,4679299414620781862582054874392293872906497066217647190450057307588505820329137985482495866021058890344543545,4679299418448537592401427214713971795912886653151792753543638151285098307177492849583388375234735276214564154,314022468031065671159074657285405337701791558708426848768427382699879358448246175963691210024602999755444250329855291,19535204946915354826514286123493401225568685080838850308735802300035468815650189797269472180638593783616836140872912191182662799710074172,571203541823825912451996842998337597622184163000286021426109351598795927041673723465123352493121408709949,4679299414620781874806758137842381599720932663298343087522692923686980259352981536833931015869032600856278334,38332820804573446186422705328619724506211671913145791138484997300868493782734006819754350776774267677471123027264,38332820804573446153047908887305578592846051255197900473785122826965629966714185529279551650078435057089258829122,4679299414620782001103983620654638481608670660387604216960351401419029161721559841571667759155314232230262083,5003424393175777384223828683693584289814110620133594732240047552224284514719775476895894270544338795781552166330041480636,8511596051213531603987424601426921973308299939741022857593678971116594082905789542352163543561666,6699966395648425841863460406089367520875203112959217006734310260880835,69726994908585222037802150884076566590490051363920573904721756970186495139575500001790014713829111236,571203542291081249072439845546139135243249256048453818418652930623481840956937104537443265573222556480969,4679299414620781862582054874392282112109839287113260661736223929653066511501512685511073010170645582836774349,9119521700718348156085531464371374970097265740424501972398637008013986005809375641459241035045892019053508047,54886124755945468206823064296047714698670941273370826788236103989731276241,69726994851541251081990190981051445227079415926142280026794987315976579215906241397319615792009033170,571203541823825911954673606588550955466793686125425993256752933596069103866965986834742761142505317709267,4679299414620781862582054874392282112109839287113059794480691555868623767569603684162746641108708736622507476,314022468031065661589685809406129532164915396333199079703895019176072421991949830793612651988070995151309617506661845,2706095543142271652785716662658117814728158,135891462873195829333067831635215136568368354161207219009345969904413551180201708637239527532769949158,135891462873195829333149349266038207169949360423356347860351583831395646645940821490574027071621805543,449627133973745338926899043297421735543691137460212363312987279130666312938987,1515240444095484163249287412366544649608171606769550208045328952084352048452959949138365929507311302201529414428804484702500003603495407495263743]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 10394447333037045743072711681883644253418638007184694645079573129492739276876636761336132087507248934109992790818998622901997322267294401975736103907164223536589302714068184942996350749314125909280030449795425605943331093710041396969743576114615094024764456389335772579079134828896986289812412071785377409801609636008508238892173738037687980113759131100954041981080132349370484822335291051791584165473810412206458016373335848970928613615886814494310463820718868857679255342700934826239005682859101173830306209538720951775336046890844701302085394135468891955928955310639608819368814002650512281087504645318504375641398046072089273976586264023353323522278511544194242966501136334654916616137749863113803941527350203677144732135268749644320153002187488010622303779792173346742537055998760836423924112894589362168014652892657755123117022863068324698252099494542963190659755163498176824599916229148225121975661655651713236053004157036239022587014138021583616547103143798252189583139477497481087874700224415354032089624076260762069688710008287136013616483486640918973915727065215370240426445648531555004707410596580567076137775699505514775328449282068561067842919843114815334151948813034327571362672196551691097229243262101507620101493521717382691740972998844169428360722620447075370110730135086884208188815360471716203745881847118278036164650273845689042163104351650024745196021050930322316230589665271859773522621945640024905753630377126128918698424295519110652681958163052164964816999215448913315332741145056505737348350478204673860278267855922191570438657429907212739038838618668093978275100405260556585669629993633258212297733612019141690018263991063503085603540373042340191004466588382711720185298804970453908319203708821646188329610286624220881820692157001087883495668925235432963309585401485731522667858545591302912102015739802762209291562608570708938986548523781410905054575520243306287124596192053813692267829225905278858739855672689653723589246444303888065401352616313089742570108187862330060087893193099639559744501352856186220020935562700018938183582645672378224176348496426426788425150514845295918641578504084418262178161207952236435966450493353765237536691958183108389653448075599173241298837073704779548115282702187641615665711217352831562179419565928578932305120805420895314148775419918818320247385601833028575063052815582584003440086358344058414921992584897395679411378008263451113389271799168310242576505571325742587937741491642107212551098696567007715220861591910044956993765859472835640180791135372610348974658508398194596657523429188578525367929045064952977322298464867826095297306172350199678275268927568920976149277805089158824201713280319648800814090439033553207749952753035123690552914845280458689023356062591853973674960704912304921022332863329867705461816297386474433794008269249245169185009499888710147575475119563309272193610027713580012784697676351210747795261474863709673533746658703043638174675138709498394831579218511460980916376236877868850025652776817923345325060916689804596010715336594060033257718404137416152044)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [8807605888944165685834627288303944626231177074379159718746780523316825957568399767118248598765019348798125695,9358045556782049847000712413574275673386805318166074098869586655831956389821452549808620929460849556307687046,4679299414620781870732686185136354148493214828749201363468250390519747600750317909161599264769393901504149127,4679299414620781862582054874392293872906497066217647190450057307588505828304992757845235702957112134346061450,4697656369089957581846309654113991194764407005859893896983160100889955797009692770897205112807232036671698574,38483200975584932510501264974312491758914599163961816169537947384224010839268287562426128180784351095842079356559,573444380992426462627419789566619169610349492008902064420409657718209636089722678139527596782221256668818,4697656369089957573698165748776015187238908472885997485245956333960699174951189430607579002175686417288640152,4679299420636255609192683970751350661156018125052369939934612914182757285172508581699393349434954031111976601,69726994908581740775147282377581478914755835906742883275543087392612424817614763065976429489581831834,573444380992426459643480371109709120387339757879105160575312667202321677466871230965059534528775549204126,8511596058176178471335192015954983306358702781413773859940343921454952161365722920992085695903391,38483200975587119861321921791360841568200601022387193416715894524617212093633366915800915864478413677458882672289,4679299420635788317194386939577406095049972535423975013067592070367749201046567202791521558092896349777409715,571203542558079628563767885077134970370000505764757534100929497502546116875751154225228776501668095309495,4697656369089957573695679010791799892374200284899413067526122341363828337631917964681724915338468162206283448,8511596051213531626219505734991631494633929061409101165421516026919582378481645671871484434429638,69726994937097757705994090689262851140549741214792201441801371935799752336555989879456158073099499207,571203541823825910959723539875188073032757426199458316134747043287784134971715944245289626410709529245386,69726994851541249078612895873268340826574783498497553172418211899112071797349831021820494455066703564,571203541823825910959723495409214125013408116102619392086136084997525980370943675045588536202691747100374,13630809339459857418953168171153112,8511596051213531729969217691626942594153531629193466601951422287333527757835640942961648591812330,571203542291117916717817235362443320475942511123565470682602087100417016588410852185435125250435089282795,172635677713468771674007944295253070430643227819238585657329619002073661882615152112580430600143758268553061595017225538602383171,3712298222218365823542095163289032987345895101797573551281769490570804543479202936663382564844133593283440772615923414874,571203541823825910959723495409214125013408116102692951872097647662727845642244782344338687584086700177244,4679299420636255572522553069715838944677872858414527131924225103909711399397145325215207216391409543218837341,38332820835931787055616947634389865008612810452557301462579545781287973684616065084434032668049363317608920758112,42723314455127926197167269487768483462038147623493435363131362702605564643927578776966719981605654300935416283194010646984546,571203542024082869582326085242238072333770193773532214924323206190142120944213665748867681971101094754181,4679299420362849268592320742479951392357271590052462960010062406103852178931640616345256461452281581972600710,69726994908581740775147282377581478914753023618039870711666175536164411891737247885310926980200380295,571203542224331654202946862676102970117296956713159876241005151536429593626528851499218868979208502228875,676029001627730954970680778228216112137017707464974483749232465013380162898752724135883056925207553709568159461259148,111664320364779717766417305209945733005,8807608129782866974004706632576723530130958804777445354906597140894816385026910568327378120924942377253189518,1075147203240287192897230809517316265400131157974697623295576369659185569567018612792596549368904849405839,571203542558136669054432302501372885271453174652403708340345274975154836341888812201402442766433938159504,571203541823825911954673606584027605895918378272871115487993841091069405929561565257986817977040362387345,72302214167524302869354949244459511075697148752560492529550959280149681736171071776584279227897171416729052624786,571203542558136666567694333111990007015784112121971010105094240097024560369685763195727450863926887167891,4842032543881388362873807578877091198474843769696738185813820946480002022432029691583218811643141775373349074944986822548,1414231471002365783229344418263257560749663294474575154013236811626819517761522798935948783391969713539902762470630417760074537744277,38332820835932880680979339139137764614700990223041783065401613843934865424644365950293654465698700270361546700694,38483200975587119861330069935266179509831245398690540589196612307607710378477445689539724783449619324957867751320,38332820851612460907926940588875717750079613760374239446130105559661094761573821277883439310533576511247563732889,38332820835930419957029901597139453750664902242899830379019582455970075102879025247880906586092451083691902482331,172635677612593479398113332307525489629623174184716956329355435441559683173114542818856773181784612049823424397519825611421497244,312770536269960503812662257508015104984977867964306882163257326107145116179044508890642973545992675183760724919906150976237713309,2572472058110489978137600416454003658548105614159523263946710237669748484361833103183036813594381204998683837635896653727,4337686864567135337353914561520301847352274417476472138335434666800144124316366826713238841175416845802793676826174666657,126831086290867991645212625959074179924270785685214960712204709725977837260664895546603426,571203541823825911457350370179668939008577970755351801476677157067934027949221328041342237994750882985892,571203541823825920409168625550400522470006856671796736764759368950135067188093563368900721494214108624805,655096685835862790349157313858418601084513069174928099143437399419031342537104073863189069823393520369538986051483558,221990000457632094463325133914453260199,315254382392007442331384517922365749393554011640984746539477499496561511362073866252842512870222351317340805107136428,8511596057678855234923595570090317300648465101543114497798662088441998683190667042932954945927086,571203541823825915435936261452534101104913875302794875271938478787889713385327472524316824078576462706672,1414231471167660046018317291510273713856714557255490062153144453380709808887160916758533677831825386219607300491471209480649254746102,826535536858461294944592652151754133710506989275008397327220731958722493608704788499940235295462422329335,38332820851608633152233790351514822937639952328205670908861269255764577246684831281499784563806672461775291660283,249128116522292859041640782703955150372108403520444607839031612076679900304361432746221214888180140036885403495054501081098860543]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 19127228525374574001112795406540050705813454100654927790027976424984758999932251016680442404683481938897537577987105154805080747479518608287371519420528451594393247124766889880963388338337599935449185345582263803771014370528425382608212543937361548245950330694331428925366047657042581595195155171459151717723285214223659063141669901551729055497498208089179669459594630969570674156567534312112635434720367860006358014953705605414329916646100552070077488986939932481618457860945061998522491581135639212314430140729366533148610663949979348379147902086438196752128668700874987061968177029181891821970745857579537437153103394500013657690015004830135264670556766462633293450164607899376664032931226773437170379631278594777189903925060032058045591230866426770649954542584454771872903381244721343825198290242240929590020007735619140056315971714103196226186189396395149153301563859064972682815068890415684543125710413171433871434866520246550802992288496263801209544570375537334429750691094559412131922063417071748548431875404611949849230851089171705703490532294537881305145337642009829117036097276620872584801863856353195858034778009719191768985664928624252639507072433227875922965416173477178819491069845845609383117013438543203565433091807662486378112370493222797756097090382105788223485104485068276877816657141323503106240395715225538444564479396329564277869360398002271094185114769616660246270764271538591646026342905347716628988301636968172678157657743857739489941327405905466158944978804996758980246808725053921384514614199705389984424455405920970232669711295332163153737050463385596478085979169676294491600977661081605057288216538024747168492571500185800283680710118889481953242276816766219897232248568660674101796397321798718312348701818162756746414492844649323882577893441630343704804646705390071613682191352665649472107654489405229329179141552452439321949599213994821181430985568635666335354531302543916195520898974289161077195685363363160544667022950366775692853589711205586070036807840507406355134525316350981001365434090199908062789224060577604567071705733173238048724218991370080057336869574000585884599132320164068193676200001718658364646150498396045685241465676419895838015165752902086085942136538806966483259895486657922392283414630607566756405125646595832071184869101758551771971482869649151889865955740908597508098371263886450700602673396616797812044549118734241976383279523534726194300595349299957233087560321666711812768567898506715434936678928382047792253670056668408761775925361411320302988044432699433722640621742023375495252266647867065548215583422555414052451545362502928069822862185398363921998399036659925428646849674443315804635692186155981434037723286190577276126548720271818842957721336652232890289118797331458397234752278427278279659342241809205327191039886875492327188184467024783749844054646511098741241341942304656870686293731147939126207213137590321283368798564351937625543611919052294333046370922514041845875341004918051464574510044877964530984713823464192313150771234854235321753037414731472814770120561895560020674374792376250918770947204350373448631416947187572418872131424814277671409272947720357351494172260956631593521367791298643538587229522299051023896267706845288014663774295763416310019239848780185024106883894118660634785109980)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [8511596051213531426130775532909245805515555669408960271882838972705613595814121171700105798072486,571203542558136669054432302503182688980736932215820548110549066155209630374747103901072028090697865345195,69726994851541248896450621998195258869327561053896653509885932102261709467391745729056543703033821466,38332820804573445018272193531021575062403803440031831340943179360812382142139647539789161459995476345422532950303,571203541823825910959723495409215560657531380153521385552985511180237526895626903986066588751230130043170,8511596051213531426130775532909245802703266966396396974806703203153056508716713710475262969362752,127612784337651527384057209231939647814,57367494382565744254408591612199770850949145552586707362225425131503840129962762768436319510414249286500039026761780395788084515439691839800199651004351326634228050,4679299420635788317189412735797339960376736582685253465441607931508941065110019707515484544814746526432737620,169496773040430760419552602052987205974,69726994908579254037163067082716770703730982433944126003284277640811479349850374746827825480661580119,69726994851541250050014042754097646475586279423750339233419699871923480386738066430845798377437903192,8511596051213531426130775532909245802703266966396396394970981195221104938060817469779203481254233,8511596051213531426130775532909245802703266966396396394970981195221104938060079600016255099189594,38332820804573445018272193531021575062403803440028540331828504019633477081270466610902626731866614357429170846046,8511596061657441126219981773591656633367888331883813652563644035131805703935888122830932108491103,571203542291081249073654050664485777431111755765961986001758183959749056231178399685238134837439434439010,571203541823825915933259497862320743071566623350409175860654011774005610061589167440462394702234636106084,100895451276667638543115206695044382959224751809956376052636249480872904298056196163070975106869213588,169494825443767399931085655425014872482,8511596057678855234923595570090317300648465101543113917962940080510047112532852286796839459600844,6253327184633818293174991013083424328094954764465803278801,4679299414620781903325261806488131527242273778486552311938465592247380241828944797474554478835242411839568342,21073691127130314086295316119050601639205809280563875513904019244035901584603801189574691764952912782568258831456096466614782,8511596061657441126201888707333375285823031822346763124341721820033867876075648318481335364729343]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2782346651024795445397697771610330031415043132027852060220304984398008061613725510923399501156732649116746206044824346099618887418436465488747943608795373553425910435290572711537484118062975360727394516698222430700438815588765345937907600065627047379081020336561707507147483872808143226569467081882181612539067609584149139594828207615165926419585834819472154793268062956670069718863050397656024922463653819219118238593372786607129269486474078308583300373215718594455927062921998947376854515320318591396527358058701618917558128083864649892572123937817574031266229297465966512894064637860475096647745856313326847902741544805447401179796515733550592642078123670968123415454368030926345926342077476060904193630389554560243006720653885607042098064233893598665366938738568976243041714258960524348299018788118498179056285746518754760603905696109742544034830533541199832402432157919198191751010776677123636406862164022430866514997726590633730841217900424391127280508896533633627257012363936442473446420218990166624041592238899435856310198902044299871501796665539161276216548251149368294629775552655432703098259467021614136152706265944310989575457477212682551393623022049320447167619195851696297830297316558446007618516321505162460638301299648281230002977764027362859959352738633161677879192592649359229807395961685024911037923802467808580084424802698777298972407954437112844721567972214286612347302390415514183112018840432370378312704856281376836222252642563886483414682038263998805765003086459087262713907571184996663240648872964311938751463570977112309008813771012840099730816088982322304795742204606047831539492203454490273479162091022965373886124664224493966937062732848240650779369498084396665281814515416283383601290452368982597843998005798547453024532589080768802022943623140893269189935597275353893316623532829977281627050137891553428418175872139141144514659082146459242176060303616481372607783569855173621446612637579669279944770051864618974269710130253655520647601236229361674216816100129110764608837798264802486903299650182716098014791936228910311780166776809919820051053309133146584917168571604530970716872531687460018935837150897283367204124388206775812670464412024802702527066551099977744645908046579176768129466379507069544622709417714155361180075277597818331821356086352189470323748780514408564150874170109815151535645249954368136958261848751869221024375747441389620615528094660269898349388151527256530514874089181620938193667288964845543377295821587515005897345207623398333136042337790467927867483367050543112967904746763682732122007376727964912568958189349617228263329429169554278734983209789243178867401595872294744061808015397682890069047402984836783349137178300658470847073115060757052795635787356102134997239269817670871167011737176653126871381125412660777417142190950782366432168353561344994926606870362252386500727107393546803863593506223503530031923494931080903866869239742114288653625230049555426558600667249399671924173686503902424)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [126832664776050021639913433315441732010732804015200679446552162120236023042623184889297838]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 431 s21 14848 (Replay.Compact.unpack 431 14848 243698951715674443199297640171435172003834330626104202107498349741685639543245556766862919946694950249257499604713988940217339060116539980421503513032014360825848526150158705789405626772944020181758542626491757226004848275043665296447136132220561275616600284380449718462409610592916420342260969312279194289138208027566810533818555482817003400737609027080763307859575594029072690320542629037394789444312071183679381247826152331686800720132980886025511661999843008883353616692573587263430417893813077401609210171519648508362499935063429603588240974026804798125266459040287194527560257819932683612005021235885262378450658719697174973530691755101704372430052954672886145029995213629704897483476114456092801371802717584535688626894194853728891043705704128104936453563516125658812563611782940845543310384519673916600862331083074582026666517136422972594511841573171232771994920581675269224135246260965772568260169934931993588091567593587202999668170990277156265569996945943504206171498661746571214869866581972375087863918082182768998697574039365318778193194947413707561395845306227321997929677575974949420104869753154447217366387148443596636276296141563836667582063992837504516491926766365659213293907937232613868811471015540838973798591655164659618063990217784825827875126729083284957083024620852594771332103004047680500215882182663209318813783150967828084561015762966908374961877814578813258840723896376512891620223259335027055983139251494951244033711313884640405509907087197955594418858390112450024762446201656996481719375494017701259249564272028674225813899106720276761073384920948477548262507582213854482616499921767453060993704954525517848443444044710222649609243037393368084215602013916233037445527951865800421409519186686770673287732793035569463863341749499125426717005966377002153440259702787981643326364340360431922734164381631580671276477952193835498030026449058282407600536671003413739821876288139031080006889620141657848397351030106671133230413121919467420915167425504272478504220221900724935860732253876391999069605446797859208814873361085881679726166445175051565221701126104015215999344164758486191955003849743987285480780146621453241701761442023817585580405390283204043647229737236961482874447452871635486590983237763275610451077813665597799525994093382157924105181668809615470996745241433797758202208790022809068747311291267956719819617687565455938945281386145784)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923695490278496079358523999198834753872534903431533895318312845320 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))) 15278
  rw [show get s22 15278 = 61514547676923695490278496079358523999198834753872534903431533895318312845320 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923695490278496079358523999198834753872534903431533895318312845320)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923695490278496079358523999198834753872534903431533895318312845320 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923695490278496079358523999198834753872534903431533895318312845320 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=24 ∨ z.val=27 ∨ z.val=45 ∨ z.val=53 ∨ z.val=73 ∨ z.val=76 ∨ z.val=96 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=168 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b22,b26,b36,b38,b48,b49,b60,b61,b62,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have b12 : total t p u 12 = false := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b26 : total t p u 26 = true := by
    have eq : total t p u 26 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b48 : total t p u 48 = false := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  have b84 : total t p u 84 = false := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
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
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b12 b13 b22 b26 b36 b38 b48 b49 b60 b61 b62 b65 b76 b77 b84 b86 b112 b113 b125 b127

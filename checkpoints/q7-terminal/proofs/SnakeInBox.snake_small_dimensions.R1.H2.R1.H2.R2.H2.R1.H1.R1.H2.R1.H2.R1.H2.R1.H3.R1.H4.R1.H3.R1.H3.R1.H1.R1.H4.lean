import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))) (.fork (leaf 4276485) (.fork (leaf 4309253) (leaf 4342021))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374789) (leaf 21441080778755)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39035280089091)))) (.fork (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4276487))) (.fork (leaf 4342023) (.fork (leaf 4374791) (leaf 13745036271623))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 18143619719177)))) (.fork (.fork (leaf 48933166587913) (leaf 57729259741193)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (.fork (leaf 4260111) (leaf 4342031))) (.fork (leaf 18143082831885) (.fork (leaf 18143082831881) (leaf 79715733987337))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 79716807745551) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))) (.fork (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 683387635040142859982382211090) (leaf 683387635040034771392100712452)) (.fork (leaf 31339638366229) (.fork (leaf 64327134912533) (leaf 4325653)))) (.fork (.fork (leaf 4342037) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832446984199))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 688339999733882083300511727622) (leaf 65426780774423)) (.fork (leaf 4325655) (.fork (leaf 18143619768341) (leaf 48929945346069)))) (.fork (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 44] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4374809) (.fork (leaf 85214231765019) (leaf 85214097530891))) (.fork (leaf 85216110813211) (.fork (leaf 85218258296859) (leaf 85214231748619))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85216110829595) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 18144022454295))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 52229017165851) (.fork (leaf 34636696870927) (leaf 708149458509379421723259224078)))) (.fork (.fork (leaf 4260127) (.fork (leaf 18144022437905) (leaf 53328528793617))) (.fork (leaf 18143888220177) (.fork (leaf 53328528777233) (leaf 713101823203226734181224775696))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 713101823203226734181224775704) (leaf 4227361)) (.fork (leaf 4325665) (.fork (leaf 4342049) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 723006552590849304252500951044) (.fork (leaf 4358437) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 30239724199943) (.fork (leaf 31339772715047) (leaf 34638307647527))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 58827831877675) (.fork (leaf 737863646672391243276268879882) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4358443) (leaf 4374827))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))) (.fork (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071037477) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4358445) (.fork (leaf 61026184060943) (leaf 25841409253391))) (.fork (leaf 61026049810447) (.fork (leaf 61026049777679) (leaf 61027123585039))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 26941189365801))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62125695672337)))) (.fork (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 98414008655923))) (.fork (leaf 31339772813363) (.fork (leaf 64325255864357) (leaf 64324987297813))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 762625468075538427215415115796) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4358453) (.fork (leaf 4374837) (leaf 767577834835439090877182820374))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 31339772813353))) (.fork (leaf 31339772813337) (.fork (leaf 31339772715033) (leaf 31339638497305))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32439015923739) (leaf 67623924883483)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645)))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 34638576148527) (leaf 34638307647519))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 46734412128261))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535388905541) (leaf 48933972287557)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 47834057990151))) (.fork (leaf 56630151012359) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 51, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106505287) (leaf 4211015)) (.fork (leaf 57729259987013) (.fork (leaf 57730333745221) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 51132458639373) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 6] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 61029271330891))) (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61028197523471))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 4342095) (.fork (leaf 44535523156041) (leaf 53331750412365))) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 62127843434569))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523123217) (leaf 62127843434513)) (.fork (leaf 53331750395977) (.fork (leaf 62127843418185) (leaf 44535388905489)))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62127843385361) (.fork (leaf 50033618231379) (leaf 63227757764691))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4342099) (.fork (leaf 4391251) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4276565) (.fork (leaf 4325717) (leaf 4342101))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4342103))) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933972287513) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 51133398294605) (leaf 68725718605901))) (.fork (leaf 53332555767885) (.fork (leaf 68725718556749) (leaf 68725718491165))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52232909938767) (leaf 52232641437727)) (.fork (leaf 4366867) (.fork (leaf 124801751228515) (leaf 124801751244899)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 61029942616163)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 57731273269289))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 57731139051561) (.fork (leaf 62129453998121) (leaf 891386950410734484999266664488)))) (.fork (.fork (leaf 4391273) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 58830516477995))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005)))) (.fork (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023743087) (leaf 4211055)) (.fork (leaf 70926084202601) (.fork (leaf 70926084202577) (leaf 70926084153425)))) (.fork (.fork (leaf 70926084153393) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 24] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 65428660183123) (leaf 65428660183091))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627683438675) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148440629) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 65428660084791))) (.fork (leaf 65427854778423) (.fork (leaf 926053502972490749277473914966) (leaf 4211063))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4301323) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619)))) (.fork (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70927023841403))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889607285) (leaf 70926889607261)) (.fork (leaf 70926889558109) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 4235779)) (.fork (leaf 70927023841393) (.fork (leaf 70926889525345) (leaf 70926889525313))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 950815326183454877938036244544) (leaf 4227457)) (.fork (leaf 4292993) (.fork (leaf 4325761) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4473221) (leaf 78624276406403))) (.fork (leaf 91818415939715) (.fork (leaf 91818818592899) (leaf 109411004637315))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 92918464454791) (.fork (leaf 110512261111943) (leaf 92918464454789)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 128106594902153) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95118293082253) (leaf 980510172086854270676569718796)) (.fork (leaf 4505997) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912857825423) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 114908697059465)))) (.fork (.fork (leaf 79724190703633) (.fork (leaf 114908697059345) (leaf 990414902064898750246514917392))) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414901474535384244131266576))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 134704470073493) (leaf 4473237)))) (.fork (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 4456855) (leaf 120407060602907))) (.fork (leaf 120407194820635) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 124805644050563) (leaf 124805778268291))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4506023) (leaf 4555175)))) (.fork (.fork (leaf 128105521160359) (.fork (leaf 128104447402121) (leaf 128104447385737))) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4571561) (.fork (leaf 129204361732267) (leaf 97318390292525))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4440493) (.fork (leaf 96218744414351) (leaf 105015105872015))) (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 131404458745999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 140203773124783) (leaf 4407727))) (.fork (leaf 4506031) (.fork (leaf 97318524526761) (leaf 106114751783085))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4555187) (leaf 1079557465668652625654730358836))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 106115288703145))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 136902151184553) (.fork (leaf 138001528610971) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691307167))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551768223) (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))) (.fork (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1119166711812874212685653246020))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473285) (leaf 1124119076801860423673539772486)) (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 4407751) (leaf 4506055)))) (.fork (.fork (leaf 4538823) (leaf 1134023806189555049689116655690)) (.fork (leaf 4407755) (.fork (leaf 4506059) (leaf 131406606491791))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)))) (.fork (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 123709085573325))) (.fork (leaf 123709085573321) (.fork (leaf 132506252353743) (leaf 123709085573265))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178595473) (leaf 123709085524113)) (.fork (leaf 132506252353681) (.fork (leaf 1148880899717676649354309533776) (leaf 141303419248849)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4538833) (leaf 120410953392339))) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121510330785989) (leaf 134705007206611)) (.fork (leaf 121510330785941) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 123709890961621) (leaf 136905641107669))) (.fork (leaf 4473301) (.fork (leaf 122609976631383) (leaf 135804653068375))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486)) (.fork (leaf 1163737994057491022557568614550) (.fork (leaf 136905775325399) (leaf 4407767)))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (.fork (leaf 136904298930389) (leaf 136904298930377))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303956119769) (leaf 122610379350171)) (.fork (leaf 121510733439131) (.fork (leaf 121510733373595) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 123709890978005))) (.fork (leaf 123709890928845) (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 140202833862875)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 140202833862815) (leaf 122610245099727))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699612367)) (.fork (leaf 140202699579551) (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960)))) (.fork (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (leaf 4588001) (leaf 127008962797667)) (.fork (leaf 133606032564323) (.fork (leaf 133606166782051) (leaf 127008828317795))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127008828055651) (leaf 133606435217507)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 135805324288227))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128108608643271) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4588007) (leaf 136905372803303))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 136904835670185)))) (.fork (.fork (leaf 1208302022488926717672722595944) (.fork (leaf 141303956250857) (leaf 4473321))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 140203907735787) (.fork (leaf 132507192090831) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485231))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131407411798191) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507057856721) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))) (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005152948451))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138005287166179) (leaf 135805995344051)) (.fork (leaf 138005018599603) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268))) (.fork (leaf 4588021) (.fork (leaf 140204444672243) (leaf 136905775538391))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 136905775440087) (.fork (leaf 140204310323415) (leaf 141304358969591)))) (.fork (.fork (leaf 136905775554793) (leaf 136905775456441)) (.fork (leaf 136905641238745) (.fork (leaf 136905641238713) (leaf 136905641107641))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (.fork (leaf 140204578857179) (leaf 140204578857083)))) (.fork (.fork (leaf 140204578791643) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578889919))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 140204310388959) (.fork (leaf 140204310388927) (leaf 140204310257855)))) (.fork (.fork (leaf 140203773386943) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))) (.fork (leaf 4432411) (.fork (leaf 4489727) (leaf 4522495))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555263) (leaf 4588031)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141303956250849) (leaf 141303956250817))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))) (.fork (leaf 1237015) (.fork (leaf 1302559) (leaf 1351717))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 32 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (leaf 1974385) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 52 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 96216998600721) (.fork (leaf 99515533533201) (leaf 137998441078801)))) (.fork (.fork (leaf 99517815234611) (.fork (leaf 138000856997941) (leaf 118211794886741))) (.fork (leaf 138003138699351) (.fork (leaf 9663807499) (leaf 9664815120))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 41 42 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214951990) (.fork (leaf 1138755) (leaf 13825064971))))) :=
  ⟨⟨⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩,⟨(jointC h 4 0 19 0 (by decide)),⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩,⟨(jointC h 4 1 26 0 (by decide)),⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825564750) (leaf 14362001419)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256))))) :=
  ⟨⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 11 0 (by decide)),⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩,⟨(jointC h 7 0 19 0 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 131951059927056) (leaf 10201751576)) (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12080799796))))) :=
  ⟨⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩,⟨(jointC h 8 1 19 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12215017526) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) :=
  ⟨⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 19 0 (by decide))⟩⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896)))) (.fork (.fork (leaf 131951596797976) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) :=
  ⟨⟨⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩,⟨(jointC h 11 0 38 0 (by decide)),⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 55 0 (by decide)),⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩,⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 1335363) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 95668786282536) (leaf 98967321215016))))) :=
  ⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩,⟨(jointC h 16 1 55 0 (by decide)),⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 113260972589096) (leaf 116559507521576)))) (.fork (.fork (leaf 117659019165736) (leaf 131952670539816)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246))))) :=
  ⟨⟨⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩,⟨(jointC h 19 0 32 1 (by decide)),⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 55 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087653934) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 131953073193006)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))))) :=
  ⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131953475846196) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14362001475) (.fork (leaf 16107044931) (leaf 16107724912))))) :=
  ⟨⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 55 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩,⟨(jointC h 32 0 42 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 131955220676686) (.fork (leaf 131955623329876) (leaf 131955757547606)))) (.fork (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963))) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2465803))))) :=
  ⟨⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947)))) (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3678219))))) :=
  ⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678347) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4071435) (leaf 4071563)))) (.fork (.fork (leaf 4137099) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (leaf 20335165456) (.fork (leaf 20737818640) (leaf 22885302288))))) :=
  ⟨⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩,⟨(endpointC h 7 0 22 0 (by decide)),⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23019520016) (leaf 28522446864)) (.fork (leaf 28925100048) (.fork (leaf 30133059600) (leaf 33354285072)))) (.fork (.fork (leaf 33891155984) (.fork (leaf 2236563) (leaf 2302099))) (.fork (leaf 2433171) (.fork (leaf 2465939) (leaf 2482323))))) :=
  ⟨⟨⟨(endpointC h 7 0 42 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩,⟨(endpointC h 7 0 22 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩,⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 21 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2531475) (leaf 2547859)) (.fork (leaf 2695315) (.fork (leaf 2728083) (leaf 2793619)))) (.fork (.fork (leaf 3022995) (.fork (leaf 3285139) (leaf 3481747))) (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3678355))))) :=
  ⟨⟨⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 26 0 (by decide))⟩,⟨(endpointC h 8 1 35 0 (by decide)),⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 55 0 (by decide)),⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩,⟨(endpointC h 8 1 22 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3793043) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4071571)))) (.fork (.fork (leaf 4137107) (leaf 18321965080)) (.fork (leaf 19932577816) (.fork (leaf 20201013272) (leaf 20335231000))))) :=
  ⟨⟨⟨(endpointC h 8 1 38 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩,⟨(endpointC h 11 0 19 0 (by decide)),⟨(endpointC h 11 0 21 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20872101912) (leaf 22080061464)) (.fork (leaf 22348496920) (.fork (leaf 24764416024) (leaf 25569722392)))) (.fork (.fork (leaf 26911899672) (.fork (leaf 28522512408) (leaf 28925165592))) (.fork (leaf 29327818776) (.fork (leaf 30133125144) (leaf 31072649240))))) :=
  ⟨⟨⟨(endpointC h 11 0 26 0 (by decide)),(endpointC h 11 0 35 0 (by decide))⟩,⟨(endpointC h 11 0 37 0 (by decide)),⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 7 1 (by decide)),⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩⟩,⟨(endpointC h 11 0 25 1 (by decide)),⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 33891221528) (.fork (leaf 2236451) (leaf 2236579)))) (.fork (.fork (leaf 2301987) (.fork (leaf 2433059) (leaf 2433187))) (.fork (leaf 2465827) (.fork (leaf 2482211) (leaf 2531363))))) :=
  ⟨⟨⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩,⟨(endpointC h 11 0 59 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 11 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩,⟨(endpointC h 16 0 21 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (.fork (leaf 3022883) (leaf 3023011)))) (.fork (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3481763))) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3940515))))) :=
  ⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 1 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩,⟨(endpointC h 16 0 31 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 17651007528) (.fork (leaf 18322096168) (leaf 18858967080)))) (.fork (.fork (leaf 19932708904) (leaf 20335362088)) (.fork (leaf 20738015272) (.fork (leaf 20872233000) (leaf 22080192552))))) :=
  ⟨⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 19 0 2 0 (by decide)),⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩,⟨(endpointC h 19 0 25 0 (by decide)),⟨(endpointC h 19 0 26 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22348628008) (leaf 22482845736)) (.fork (leaf 22885498920) (.fork (leaf 23019716648) (leaf 23959240744)))) (.fork (.fork (leaf 24764547112) (.fork (leaf 25569853480) (leaf 26106724392))) (.fork (leaf 26912030760) (.fork (leaf 28925296680) (leaf 29327949864))))) :=
  ⟨⟨⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 38 0 (by decide))⟩,⟨(endpointC h 19 0 41 0 (by decide)),⟨(endpointC h 19 0 42 0 (by decide)),(endpointC h 19 0 49 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 55 0 (by decide)),⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 1 1 (by decide))⟩⟩,⟨(endpointC h 19 0 7 1 (by decide)),⟨(endpointC h 19 0 22 1 (by decide)),(endpointC h 19 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133256232) (leaf 31609651240)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 33891352616)))) (.fork (.fork (leaf 34294005800) (.fork (leaf 18322145326) (leaf 18859016238))) (.fork (leaf 19932758062) (.fork (leaf 20738064430) (leaf 22080241710))))) :=
  ⟨⟨⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 42 1 (by decide))⟩,⟨(endpointC h 19 0 47 1 (by decide)),⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 62 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩⟩,⟨(endpointC h 22 0 19 0 (by decide)),⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22348677166) (leaf 23959289902)) (.fork (leaf 24764596270) (.fork (leaf 25569902638) (leaf 26912079918)))) (.fork (.fork (leaf 28522692654) (.fork (leaf 30133305390) (leaf 32280789038))) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 18322194484))))) :=
  ⟨⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 49 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 19 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859065396) (leaf 19932807220)) (.fork (leaf 20335460404) (.fork (leaf 22080290868) (leaf 22348726324)))) (.fork (.fork (leaf 24764645428) (leaf 26912129076)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30133354548))))) :=
  ⟨⟨⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31072878644) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 33891450932) (leaf 34294104116)))) (.fork (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 20201259062))) (.fork (leaf 20738129974) (.fork (leaf 22080307254) (leaf 22348742710))))) :=
  ⟨⟨⟨(endpointC h 25 0 38 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 25 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 7 0 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 21 0 (by decide))⟩⟩,⟨(endpointC h 26 0 25 0 (by decide)),⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764661814) (leaf 26912145462)) (.fork (leaf 28522758198) (.fork (leaf 30133370934) (leaf 32280854582)))) (.fork (.fork (leaf 33354596406) (.fork (leaf 33891467318) (leaf 2236483))) (.fork (leaf 2236611) (.fork (leaf 2302019) (leaf 2433091))))) :=
  ⟨⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 19 1 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩,⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433219) (leaf 2531395)) (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2728003)))) (.fork (.fork (leaf 2744387) (.fork (leaf 3022915) (leaf 3023043))) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3481667))))) :=
  ⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩⟩,⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481795) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3940419) (leaf 3940547)))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (.fork (leaf 18322407502) (leaf 18859278414))))) :=
  ⟨⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 1 59 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933020238) (leaf 20201455694)) (.fork (leaf 20738326606) (.fork (leaf 22080503886) (leaf 22348939342)))) (.fork (.fork (leaf 26912342094) (.fork (leaf 28522954830) (leaf 28925608014))) (.fork (leaf 30133567566) (.fork (leaf 33354793038) (leaf 33891663950))))) :=
  ⟨⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 21 0 (by decide))⟩,⟨(endpointC h 38 0 25 0 (by decide)),⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17651368020) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 22080553044) (leaf 26912391252)))) (.fork (.fork (leaf 30133616724) (.fork (leaf 33354842196) (leaf 18322473046))) (.fork (leaf 19933085782) (.fork (leaf 24764923990) (leaf 26912407638))))) :=
  ⟨⟨⟨(endpointC h 41 0 2 0 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩,⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133633110) (leaf 33354858582)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 19933298800)))) (.fork (.fork (leaf 20201734256) (.fork (leaf 20335951984) (leaf 20738605168))) (.fork (leaf 22080782448) (.fork (leaf 22349217904) (leaf 23020306544))))) :=
  ⟨⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 21 0 (by decide)),⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩,⟨(endpointC h 55 0 35 0 (by decide)),⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25570443376) (leaf 26912620656)) (.fork (leaf 28523233392) (.fork (leaf 30133846128) (leaf 31476023408)))) (.fork (.fork (leaf 32281329776) (leaf 33355071600)) (.fork (leaf 33891942512) (.fork (leaf 46843117578) (leaf 8176315))))) :=
  ⟨⟨⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 59 1 (by decide)),⟨(missingC h 4 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46977351692) (leaf 69532967613)) (.fork (leaf 8782861) (.fork (leaf 9077809) (leaf 47380054034)))) (.fork (.fork (leaf 76915843779) (.fork (leaf 9684091) (leaf 9979039))) (.fork (leaf 10273987) (.fork (leaf 10568935) (leaf 48051224604))))) :=
  ⟨⟨⟨(missingC h 5 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 2 (by decide) (by decide)),(missingC h 8 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 3 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 3 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 3 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 3 (by decide) (by decide)),(missingC h 13 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 89131147981) (leaf 11175217)) (.fork (leaf 48319692832) (.fork (leaf 94097810129) (leaf 48453926946)))) (.fork (.fork (leaf 96648258259) (.fork (leaf 48588161060) (leaf 99198706389))) (.fork (leaf 12404167) (.fork (leaf 48856629288) (leaf 104165368537))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 4 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 4 (by decide) (by decide))⟩,⟨(missingC h 15 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 5 (by decide)),(missingC h 16 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 6 (by decide)),⟨(missingC h 17 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 7 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 7 (by decide) (by decide)),⟨(missingC h 19 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48990863402) (leaf 106715816667)) (.fork (leaf 13321783) (.fork (leaf 13616731) (leaf 13911679)))) (.fork (.fork (leaf 14206627) (.fork (leaf 14501575) (leaf 14796523))) (.fork (leaf 15091471) (.fork (leaf 50064736314) (leaf 126179762923))))) :=
  ⟨⟨⟨(missingC h 20 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide) (by decide)),⟨(missingC h 28 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 15697753) (leaf 15992701)) (.fork (leaf 16287649) (.fork (leaf 50601672770) (leaf 135978853107)))) (.fork (.fork (leaf 16893931) (.fork (leaf 50870140998) (leaf 140945515255))) (.fork (leaf 17500213) (.fork (leaf 17795161) (leaf 18090109))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 10 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 10 (by decide) (by decide)),⟨(missingC h 32 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 11 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 11 (by decide) (by decide)),⟨(missingC h 34 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 12 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 12 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 12 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18385057) (leaf 18680005)) (.fork (leaf 18974953) (.fork (leaf 19269901) (leaf 19564849)))) (.fork (.fork (leaf 19859797) (.fork (leaf 52212482138) (leaf 165241889547))) (.fork (leaf 20466079) (.fork (leaf 52480950366) (leaf 170208551695))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 12 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 12 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 12 (by decide) (by decide)),⟨(missingC h 44 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 13 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 13 (by decide) (by decide)),⟨(missingC h 46 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21072361) (leaf 21367309)) (.fork (leaf 21662257) (.fork (leaf 21957205) (leaf 22252153)))) (.fork (.fork (leaf 53286355050) (.fork (leaf 184840069915) (leaf 53420589164))) (.fork (leaf 187390518045) (.fork (leaf 23169769) (leaf 23464717))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 52 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide)),(missingC h 53 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53823291506) (leaf 194773394211)) (.fork (leaf 53957525620) (.fork (leaf 197323842341) (leaf 24382333)))) (.fork (.fork (leaf 24677281) (.fork (leaf 24972229) (leaf 25267177))) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))) :=
  ⟨⟨⟨(missingC h 56 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide))⟩,⟨(missingC h 57 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))) (.fork (leaf 4276485) (.fork (leaf 4309253) (leaf 4342021)))))) (.fork (.fork (.fork (.fork (leaf 4374789) (leaf 21441080778755)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39035280089091)))) (.fork (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4276487))) (.fork (leaf 4342023) (.fork (leaf 4374791) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 18143619719177)))) (.fork (.fork (leaf 48933166587913) (leaf 57729259741193)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))))) (.fork (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (.fork (leaf 4260111) (leaf 4342031))) (.fork (leaf 18143082831885) (.fork (leaf 18143082831881) (leaf 79715733987337))))) (.fork (.fork (.fork (leaf 79716807745551) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))) (.fork (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))))) (.fork (.fork (.fork (leaf 683387635040142859982382211090) (leaf 683387635040034771392100712452)) (.fork (leaf 31339638366229) (.fork (leaf 64327134912533) (leaf 4325653)))) (.fork (.fork (leaf 4342037) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832446984199)))))) (.fork (.fork (.fork (.fork (leaf 688339999733882083300511727622) (leaf 65426780774423)) (.fork (leaf 4325655) (.fork (leaf 18143619768341) (leaf 48929945346069)))) (.fork (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4374809) (.fork (leaf 85214231765019) (leaf 85214097530891))) (.fork (leaf 85216110813211) (.fork (leaf 85218258296859) (leaf 85214231748619))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85216110829595) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 18144022454295))))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 52229017165851) (.fork (leaf 34636696870927) (leaf 708149458509379421723259224078)))) (.fork (.fork (leaf 4260127) (.fork (leaf 18144022437905) (leaf 53328528793617))) (.fork (leaf 18143888220177) (.fork (leaf 53328528777233) (leaf 713101823203226734181224775696)))))) (.fork (.fork (.fork (.fork (leaf 713101823203226734181224775704) (leaf 4227361)) (.fork (leaf 4325665) (.fork (leaf 4342049) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 723006552590849304252500951044) (.fork (leaf 4358437) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 30239724199943) (.fork (leaf 31339772715047) (leaf 34638307647527))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 58827831877675) (.fork (leaf 737863646672391243276268879882) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4358443) (leaf 4374827)))))) (.fork (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))) (.fork (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4358445) (.fork (leaf 61026184060943) (leaf 25841409253391))) (.fork (leaf 61026049810447) (.fork (leaf 61026049777679) (leaf 61027123585039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 26941189365801))))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62125695672337)))) (.fork (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 98414008655923))) (.fork (leaf 31339772813363) (.fork (leaf 64325255864357) (leaf 64324987297813)))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 762625468075538427215415115796) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4358453) (.fork (leaf 4374837) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 31339772813353))) (.fork (leaf 31339772813337) (.fork (leaf 31339772715033) (leaf 31339638497305)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 32439015923739) (leaf 67623924883483)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645)))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 34638576148527) (leaf 34638307647519))))) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 46734412128261)))))) (.fork (.fork (.fork (.fork (leaf 44535388905541) (leaf 48933972287557)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 47834057990151))) (.fork (leaf 56630151012359) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))))) (.fork (.fork (.fork (leaf 48934106505287) (leaf 4211015)) (.fork (leaf 57729259987013) (.fork (leaf 57730333745221) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 51132458639373) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 61029271330891))) (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61028197523471))))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 4342095) (.fork (leaf 44535523156041) (leaf 53331750412365))) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 62127843434569)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535523123217) (leaf 62127843434513)) (.fork (leaf 53331750395977) (.fork (leaf 62127843418185) (leaf 44535388905489)))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62127843385361) (.fork (leaf 50033618231379) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4342099) (.fork (leaf 4391251) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4276565) (.fork (leaf 4325717) (leaf 4342101)))))) (.fork (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4342103))) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 51133398294605) (leaf 68725718605901))) (.fork (leaf 53332555767885) (.fork (leaf 68725718556749) (leaf 68725718491165))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232909938767) (leaf 52232641437727)) (.fork (leaf 4366867) (.fork (leaf 124801751228515) (leaf 124801751244899)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267))))) (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 61029942616163)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 57731273269289)))))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 57731139051561) (.fork (leaf 62129453998121) (leaf 891386950410734484999266664488)))) (.fork (.fork (leaf 4391273) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 58830516477995))))) (.fork (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005)))) (.fork (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023743087) (leaf 4211055)) (.fork (leaf 70926084202601) (.fork (leaf 70926084202577) (leaf 70926084153425)))) (.fork (.fork (leaf 70926084153393) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))))) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 65428660183123) (leaf 65428660183091)))))) (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148440629) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 65428660084791))) (.fork (leaf 65427854778423) (.fork (leaf 926053502972490749277473914966) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4301323) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619)))) (.fork (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70927023841403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889607285) (leaf 70926889607261)) (.fork (leaf 70926889558109) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 4235779)) (.fork (leaf 70927023841393) (.fork (leaf 70926889525345) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 950815326183454877938036244544) (leaf 4227457)) (.fork (leaf 4292993) (.fork (leaf 4325761) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4473221) (leaf 78624276406403))) (.fork (leaf 91818415939715) (.fork (leaf 91818818592899) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 92918464454791) (.fork (leaf 110512261111943) (leaf 92918464454789)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 128106594902153) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 980510172086854270676569718796)) (.fork (leaf 4505997) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))))) (.fork (.fork (.fork (leaf 114912857825423) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 114908697059465)))) (.fork (.fork (leaf 79724190703633) (.fork (leaf 114908697059345) (leaf 990414902064898750246514917392))) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414901474535384244131266576)))))) (.fork (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 134704470073493) (leaf 4473237)))) (.fork (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 4456855) (leaf 120407060602907))) (.fork (leaf 120407194820635) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758)))))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4506023) (leaf 4555175)))) (.fork (.fork (leaf 128105521160359) (.fork (leaf 128104447402121) (leaf 128104447385737))) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4571561) (.fork (leaf 129204361732267) (leaf 97318390292525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4440493) (.fork (leaf 96218744414351) (leaf 105015105872015))) (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 131404458745999)))))) (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 140203773124783) (leaf 4407727))) (.fork (leaf 4506031) (.fork (leaf 97318524526761) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4555187) (leaf 1079557465668652625654730358836))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 136902151184553) (.fork (leaf 138001528610971) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551768223) (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))) (.fork (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1119166711812874212685653246020))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 1124119076801860423673539772486)) (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 4407751) (leaf 4506055)))) (.fork (.fork (leaf 4538823) (leaf 1134023806189555049689116655690)) (.fork (leaf 4407755) (.fork (leaf 4506059) (leaf 131406606491791))))) (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)))) (.fork (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 123709085573325))) (.fork (leaf 123709085573321) (.fork (leaf 132506252353743) (leaf 123709085573265)))))) (.fork (.fork (.fork (.fork (leaf 132505178595473) (leaf 123709085524113)) (.fork (leaf 132506252353681) (.fork (leaf 1148880899717676649354309533776) (leaf 141303419248849)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4538833) (leaf 120410953392339))) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))))) (.fork (.fork (.fork (leaf 121510330785989) (leaf 134705007206611)) (.fork (leaf 121510330785941) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 123709890961621) (leaf 136905641107669))) (.fork (leaf 4473301) (.fork (leaf 122609976631383) (leaf 135804653068375))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486)) (.fork (leaf 1163737994057491022557568614550) (.fork (leaf 136905775325399) (leaf 4407767)))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (.fork (leaf 136904298930389) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 141303956119769) (leaf 122610379350171)) (.fork (leaf 121510733439131) (.fork (leaf 121510733373595) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 123709890978005))) (.fork (leaf 123709890928845) (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)))))) (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 140202833862875)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 140202833862815) (leaf 122610245099727))))) (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699612367)) (.fork (leaf 140202699579551) (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960)))) (.fork (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (leaf 4588001) (leaf 127008962797667)) (.fork (leaf 133606032564323) (.fork (leaf 133606166782051) (leaf 127008828317795))))) (.fork (.fork (.fork (leaf 127008828055651) (leaf 133606435217507)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4588007) (leaf 136905372803303))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 136904835670185)))) (.fork (.fork (leaf 1208302022488926717672722595944) (.fork (leaf 141303956250857) (leaf 4473321))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 140203907735787) (.fork (leaf 132507192090831) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485231))))) (.fork (.fork (.fork (leaf 131407411798191) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507057856721) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))) (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 135805995344051)) (.fork (leaf 138005018599603) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268))) (.fork (leaf 4588021) (.fork (leaf 140204444672243) (leaf 136905775538391))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 136905775440087) (.fork (leaf 140204310323415) (leaf 141304358969591)))) (.fork (.fork (leaf 136905775554793) (leaf 136905775456441)) (.fork (leaf 136905641238745) (.fork (leaf 136905641238713) (leaf 136905641107641))))) (.fork (.fork (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (.fork (leaf 140204578857179) (leaf 140204578857083)))) (.fork (.fork (leaf 140204578791643) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 140204310388959) (.fork (leaf 140204310388927) (leaf 140204310257855)))) (.fork (.fork (leaf 140203773386943) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))) (.fork (leaf 4432411) (.fork (leaf 4489727) (leaf 4522495))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 4588031)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141303956250849) (leaf 141303956250817))))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))) (.fork (leaf 1237015) (.fork (leaf 1302559) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (leaf 1974385) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))))) (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 96216998600721) (.fork (leaf 99515533533201) (leaf 137998441078801)))) (.fork (.fork (leaf 99517815234611) (.fork (leaf 138000856997941) (leaf 118211794886741))) (.fork (leaf 138003138699351) (.fork (leaf 9663807499) (leaf 9664815120)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214951990) (.fork (leaf 1138755) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13825564750) (leaf 14362001419)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 131951059927056) (leaf 10201751576)) (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896)))) (.fork (.fork (leaf 131951596797976) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 1335363) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 95668786282536) (leaf 98967321215016)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 113260972589096) (leaf 116559507521576)))) (.fork (.fork (leaf 117659019165736) (leaf 131952670539816)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 131953073193006)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))))) (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14362001475) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 131955220676686) (.fork (leaf 131955623329876) (leaf 131955757547606)))) (.fork (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963))) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2465803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947)))) (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3678219))))) (.fork (.fork (.fork (leaf 3678347) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4071435) (leaf 4071563)))) (.fork (.fork (leaf 4137099) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (leaf 20335165456) (.fork (leaf 20737818640) (leaf 22885302288)))))) (.fork (.fork (.fork (.fork (leaf 23019520016) (leaf 28522446864)) (.fork (leaf 28925100048) (.fork (leaf 30133059600) (leaf 33354285072)))) (.fork (.fork (leaf 33891155984) (.fork (leaf 2236563) (leaf 2302099))) (.fork (leaf 2433171) (.fork (leaf 2465939) (leaf 2482323))))) (.fork (.fork (.fork (leaf 2531475) (leaf 2547859)) (.fork (leaf 2695315) (.fork (leaf 2728083) (leaf 2793619)))) (.fork (.fork (leaf 3022995) (.fork (leaf 3285139) (leaf 3481747))) (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3678355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3793043) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4071571)))) (.fork (.fork (leaf 4137107) (leaf 18321965080)) (.fork (leaf 19932577816) (.fork (leaf 20201013272) (leaf 20335231000))))) (.fork (.fork (.fork (leaf 20872101912) (leaf 22080061464)) (.fork (leaf 22348496920) (.fork (leaf 24764416024) (leaf 25569722392)))) (.fork (.fork (leaf 26911899672) (.fork (leaf 28522512408) (leaf 28925165592))) (.fork (leaf 29327818776) (.fork (leaf 30133125144) (leaf 31072649240)))))) (.fork (.fork (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 33891221528) (.fork (leaf 2236451) (leaf 2236579)))) (.fork (.fork (leaf 2301987) (.fork (leaf 2433059) (leaf 2433187))) (.fork (leaf 2465827) (.fork (leaf 2482211) (leaf 2531363))))) (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (.fork (leaf 3022883) (leaf 3023011)))) (.fork (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3481763))) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3940515))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 17651007528) (.fork (leaf 18322096168) (leaf 18858967080)))) (.fork (.fork (leaf 19932708904) (leaf 20335362088)) (.fork (leaf 20738015272) (.fork (leaf 20872233000) (leaf 22080192552))))) (.fork (.fork (.fork (leaf 22348628008) (leaf 22482845736)) (.fork (leaf 22885498920) (.fork (leaf 23019716648) (leaf 23959240744)))) (.fork (.fork (leaf 24764547112) (.fork (leaf 25569853480) (leaf 26106724392))) (.fork (leaf 26912030760) (.fork (leaf 28925296680) (leaf 29327949864)))))) (.fork (.fork (.fork (.fork (leaf 30133256232) (leaf 31609651240)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 33891352616)))) (.fork (.fork (leaf 34294005800) (.fork (leaf 18322145326) (leaf 18859016238))) (.fork (leaf 19932758062) (.fork (leaf 20738064430) (leaf 22080241710))))) (.fork (.fork (.fork (leaf 22348677166) (leaf 23959289902)) (.fork (leaf 24764596270) (.fork (leaf 25569902638) (leaf 26912079918)))) (.fork (.fork (leaf 28522692654) (.fork (leaf 30133305390) (leaf 32280789038))) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 18322194484))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18859065396) (leaf 19932807220)) (.fork (leaf 20335460404) (.fork (leaf 22080290868) (leaf 22348726324)))) (.fork (.fork (leaf 24764645428) (leaf 26912129076)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30133354548))))) (.fork (.fork (.fork (leaf 31072878644) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 33891450932) (leaf 34294104116)))) (.fork (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 20201259062))) (.fork (leaf 20738129974) (.fork (leaf 22080307254) (leaf 22348742710)))))) (.fork (.fork (.fork (.fork (leaf 24764661814) (leaf 26912145462)) (.fork (leaf 28522758198) (.fork (leaf 30133370934) (leaf 32280854582)))) (.fork (.fork (leaf 33354596406) (.fork (leaf 33891467318) (leaf 2236483))) (.fork (leaf 2236611) (.fork (leaf 2302019) (leaf 2433091))))) (.fork (.fork (.fork (leaf 2433219) (leaf 2531395)) (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2728003)))) (.fork (.fork (leaf 2744387) (.fork (leaf 3022915) (leaf 3023043))) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3481667))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3481795) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3940419) (leaf 3940547)))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (.fork (leaf 18322407502) (leaf 18859278414))))) (.fork (.fork (.fork (leaf 19933020238) (leaf 20201455694)) (.fork (leaf 20738326606) (.fork (leaf 22080503886) (leaf 22348939342)))) (.fork (.fork (leaf 26912342094) (.fork (leaf 28522954830) (leaf 28925608014))) (.fork (leaf 30133567566) (.fork (leaf 33354793038) (leaf 33891663950)))))) (.fork (.fork (.fork (.fork (leaf 17651368020) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 22080553044) (leaf 26912391252)))) (.fork (.fork (leaf 30133616724) (.fork (leaf 33354842196) (leaf 18322473046))) (.fork (leaf 19933085782) (.fork (leaf 24764923990) (leaf 26912407638))))) (.fork (.fork (.fork (leaf 30133633110) (leaf 33354858582)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 19933298800)))) (.fork (.fork (leaf 20201734256) (.fork (leaf 20335951984) (leaf 20738605168))) (.fork (leaf 22080782448) (.fork (leaf 22349217904) (leaf 23020306544)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25570443376) (leaf 26912620656)) (.fork (leaf 28523233392) (.fork (leaf 30133846128) (leaf 31476023408)))) (.fork (.fork (leaf 32281329776) (leaf 33355071600)) (.fork (leaf 33891942512) (.fork (leaf 46843117578) (leaf 8176315))))) (.fork (.fork (.fork (leaf 46977351692) (leaf 69532967613)) (.fork (leaf 8782861) (.fork (leaf 9077809) (leaf 47380054034)))) (.fork (.fork (leaf 76915843779) (.fork (leaf 9684091) (leaf 9979039))) (.fork (leaf 10273987) (.fork (leaf 10568935) (leaf 48051224604)))))) (.fork (.fork (.fork (.fork (leaf 89131147981) (leaf 11175217)) (.fork (leaf 48319692832) (.fork (leaf 94097810129) (leaf 48453926946)))) (.fork (.fork (leaf 96648258259) (.fork (leaf 48588161060) (leaf 99198706389))) (.fork (leaf 12404167) (.fork (leaf 48856629288) (leaf 104165368537))))) (.fork (.fork (.fork (leaf 48990863402) (leaf 106715816667)) (.fork (leaf 13321783) (.fork (leaf 13616731) (leaf 13911679)))) (.fork (.fork (leaf 14206627) (.fork (leaf 14501575) (leaf 14796523))) (.fork (leaf 15091471) (.fork (leaf 50064736314) (leaf 126179762923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15697753) (leaf 15992701)) (.fork (leaf 16287649) (.fork (leaf 50601672770) (leaf 135978853107)))) (.fork (.fork (leaf 16893931) (.fork (leaf 50870140998) (leaf 140945515255))) (.fork (leaf 17500213) (.fork (leaf 17795161) (leaf 18090109))))) (.fork (.fork (.fork (leaf 18385057) (leaf 18680005)) (.fork (leaf 18974953) (.fork (leaf 19269901) (leaf 19564849)))) (.fork (.fork (leaf 19859797) (.fork (leaf 52212482138) (leaf 165241889547))) (.fork (leaf 20466079) (.fork (leaf 52480950366) (leaf 170208551695)))))) (.fork (.fork (.fork (.fork (leaf 21072361) (leaf 21367309)) (.fork (leaf 21662257) (.fork (leaf 21957205) (leaf 22252153)))) (.fork (.fork (leaf 53286355050) (.fork (leaf 184840069915) (leaf 53420589164))) (.fork (leaf 187390518045) (.fork (leaf 23169769) (leaf 23464717))))) (.fork (.fork (.fork (leaf 53823291506) (leaf 194773394211)) (.fork (leaf 53957525620) (.fork (leaf 197323842341) (leaf 24382333)))) (.fork (.fork (leaf 24677281) (.fork (leaf 24972229) (leaf 25267177))) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348553,513829190448619188720341004,329669314667782341886561420658827857935,1862084285640941804983915515924,285804709508823820836869160395959898133,15659842670925289361162544214577272,2416720107538710112580162195578,26611551472501694385986224773140604,297767842154853557047076814216054706302,2535586541190792238241093783688,43974660955555465882030788471492746,4476666847251496850742612988043,779294511248,204715715923834479875035254791665914003,26611551468874179003327384360587436,180786690887054981592196098807461843124,22717804197570936019325552790081743,2795589178279578608743152335584827031729545696354209435859,38944762041267400733681391961641174,42512821916204311943080085215842519,38944762048520955777485351886524634,180786690887057399296261342489443832051,225985959915699185630443369616426799348,1851276983629407728684592083897777163899125,16227383606804815303860664960028918,32886730854116157514563312765433374896712696566013,4496476306026850073976747790594,29856974738307891843248747082846470,25151990491887668129870123727786248,329669314529127012267222960764056244489,2177945403340812686520137377560824216293652,22717804196366732980586534314742040,22068687851214777970012097658523935,334986226591506927531424742891830645028,204715715923834479727461302201989501314,3437802975896344939956328151842848774831552793565198170020021473284497,204715716399240931661029344854877540755,43567269502090665129625028923593109,1889952173000483570310421478920320449841679876318822649587813393057898860724916635,186104251986542214742670987781759832477,1889952173000483558790885241394216285834681872109655888072413959592757803044966824,196739373710084838569004015051107209641,4753999269073820604872522731946,22717804196366732980586532435136940,281811994949073091083036218040371122605,34400878286054996355003299541553584,139864740273,145237709234,110339658164,3644650234838908657026756776373,297766625527204496884829708158133866934,281815159004971260743622292214492959160,3644650234838908665822849798585,24989711405599679413259709092336059,147387617724,29856974738307892383682901658997182,2951377208353343733151826252224,149531234753,139865002434,133428187588,129667797446,146311647687,142013272520,3644632100508856551023087981001,2341300877964058310528334680027441021751754,1287211731688800043706501192404475069912759643485245900,159516447083345077272912675471578501581,101030090274871637800221066389944144334,3288099320137791868688260272591,3288099321908733349556975440336,2991094064391856910206391095762,3268289863133344097525284803027,1393966071032206892330924618769496099525077,3437802975896344939956327750402210617678860835819034438811587426161112,19797543375052570856361804223353309,2206991148294064896001969964121238533673771585601999573470,26611640623527778859129845882032607,220668398984603230484223859161219600866,230707052368223090672617364941167897641166667505905910765523358475600771453412,289791906223162394432705172794662064613,196739374274607258476056057037340283366,24015492156778941549673108508283368,1889952173000483558790081453598047417476437340208381577522736731337399236238807535,165506492359890258497954821390147686903,1897368297116556808404778771985355704804919105622464902139861014801825597880046079]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 146047230103925940783351343736134282387965606694859289730025461992216268839085109979181587653392079946393769777890583108449678364597061254952625020610083073911454526498362681442899029573148961951992382476722197137522980304349903730587031577718227957515299155688410256212638513940535855708194241149241818492797325764647476039840917701658195493049499644620710353650636399871686878853651419699068908026198280459154668271408926233221695653336824567387134956640899481480618746708827872663500107598566701282650531789313564272906682192967890007537694979723742424437074147011428939917589374788325929536745933529577215226075969860533728560221330455168880971347804690235981083639750038707979189550959812046346403164878644441801521110734518742648287939329908209761235914857172243536552634445847103461370866158500487756989449626727409584182726207862237396140283389944804456204707763757718340256071024131647359498258965245946415147348193938108095478866603456967460275795484900623452072140353621951353745735450383834287795410217964186776787690755344671859144112871520939470676402638765761398048735740865112756031299062661028915076612862692773158951244736495146096684184328090408808671898280110675292517083512164501667416799971669075261780792896539801124609564633804009285365290674988355890467651299124444794261703452302813418674169326430092065710767061928018416872898023427164591607243796097007209386684320968263214746271343912947366609953538314630052397075413589142227358729982625685811343230302113447748467638154258385370381340474395642427404588927999540051186029416762484935589380339275184422158912791114892620959474050195220790789656120756901865915789525854512209498978233657480167506439767212509858848166574257893264876093577356622315450411967345667377993861437512318609617853859410510726943987419912988007363484456047904330305339011188863790707707451126080396650925702039861287548546792489245796642318099783037102114930646788117259501156412842443157234035284575946744510162216958767835358713493799340870506528289509480895975263653049459569856817354027425009651208486171795180742593205924249375873287838477558288795504672648444261147340359554788705207441432005707149109697764462049456352669108122501852855067572126081080078848013444627687633356370893582317833985184719388549948944553990975847274777390601042880782934040440387786817368998567883356117196710642849454225737007039126705235358064042311296742480572970649479452671091745578712114082081940430336067654573419945343097328617367362699805598663941771316903371715703456460992715592935973938830940066767809751405805445631515738941325395708050251088906999943092264202380932323002442040985508505283617563940373511848118121553577145557888999681294606795840011557630969103728086258663951660602252678519827903284947475968499032373109683086299794251748792244598782248602582981065729942013977606012561559685646677002941297668480938042230094125323411783584077599327392667225397559668554916342422933758144057182501912981589137154056687172625079122062872763801413776359934575335643333475984900057789509306726807303528854085871424968878118675158511983700125646712731862432741305367491371867969705431884205391910559757599644717054)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3624840776063483376198047175183,225985960004859882678661500509356692000,24015492156778941693797094019338795,196739374185455023761037313553412002349,24016036828635119678110564402598447,2177964678688214697677821434983189379027519,265862476172014914599720371987679810112,43162096766047774152942870219264577,24989711368122979023220606944547395,2341300877964058310528334680080217579885124,220668398865760987745790957904384791110,43242750948432238402841872903017032,180786690857339584946068513693184037449,29858083935000943687662457752916669,4199373111202938668743448072894,34401432955729768821830085427598016,9517280827187756944311884588382773647644544394144372435803118374556354,26349336802986328714287569062452357648131626094855068236250378242940648152100515517123,231768110655177177376753039822591372354738374227626994202924371631993900812806722990543559,265862476172014914599720371986606068424,4679294939232693221370652563541156649278472369945279838724462105348745585318193215139479190799012004365767371,4912455596463784758257670165200,148459852499,36348465030176330186136438178845397,297767761025218769955777781656116531928,8511587902074554745493101832850572849450106954979603850979688218067334046257865675458421777142490,38944752137747086360565000124240603,180786691213871151963536491380830638812,40891863459700451058728490971697886,334986145461866095073265998020944335583,36348603640774365979220955191317217,244597423605431251003163465779297948387,4536095224758220198756466627300,22068687848796335998934887491474150,41657524977320113908159717963498964063937754141418,2795589178279578608735842149644263346977369473755260228331,32453915510862602248077773164221165,285803329997958016003047179914728379118,35374632025900666463176820036080368,12132727059715041542094767023305846958258918129,2994150966372415803229320355381617357260864314863863643428941671806876083434197746,159519692466975041696094689461447201526,4912455596463820795857493037815,1644360048722908113336188652890461175059192,329669314529129430118844100839923421946,2177964678688214697677821434996383518561019,308309292158608256831066876,571202995178026876395205751471900852420056398453410399527612591250468096485606875392527306007289967416097,33816470357477097137748749588930406998834080528108082279009948661772681763162057773858,44542568424457712653901311507501860,113278777098418822272698911679437475072252835992360,19310735824332138836455026089268010,319034273459795795980652983019463775020,111667484381026326074902016743526929201,23447356888771741744569669006988084,41945152189828673927506035142103861,1312278360656566628333307495700402549822263,220668399459952862018772237913366631225,1807715528375983369304425462184607456072507,367306195531590850216887340311363386452278827327910964623241738891753243972412,220668399459952862018772224714126824254,24016036850396227171037260188619584,2733473160643470340087429075777,204715715923870748239973569215937516355,200727545010068633427437175704557556550,33330803134420664870018884112224527272173478818345047398696995559337955691860755649352,1393924860095964972515950485743240315933513,38944762048520955687408959950426955,319034273459798214422588022636518839117,26611551472501694331934218119287630,3941850149484205748954369037135,29856974723799453788243500499112784,24502874109260193320881697697502038,24502874146735860711267074377716567,10705582850732273187104527073863749833375617881,8511587904561595886362208980042141742216029168744791213259304283282952735695688009948007813550941,220668398984582678007402633110841856864,220668398984575424452448907742681633633,200734117808355358642840545602935657315,40242836263157024156072184019194726,26936099741556029352577140663915370,2236792334558610117551674971319037944292424525224915010840311556339408291034622296589413553003,265862475865002157194043504385235358573,180786690877146625427060612515202601838,69726928093788784596242569155619815997197215173723784749666562936270331173667611573536746850969129842,180786690887057403723516010550748517235,33087969522892449059673312183368999356936204391125250042325104540265186466504447005557,32453915510862602248077773164024695,4199373112531194322840518398842,297460470655,2599543206155136,2920630129693569,3083387378635650,3329708048159619,29294743692900078468,455856722821,484851291014,4134648807789447,524047651720,592775517065,612105229194,631434941323,650764653452,719492518799,42837340469862738669863241236419480,43162591934802553608735312398390170,5268800961895575607762986800027,5189572799381311270169442849692,43486615319706200879726026239841183,33877178760359151171214982773518641964666655741828461639049067799577022522074720539553,33391511537302718903485117296812762238006054032065426758736114697142296450773418415010,44623321634791469722681343337698211,33270094731538611160072011737133704254433930032286388122442461953678208743242435302308,33512928343066827293936944475486644117764230887167905562598938504895571778893086364581,33877178760359151494734343583016053912759682169490181722833653331721616332369062957990,33634345148830935360869410844663114049429381314608664282677176780504253296718411895719,44623698062872319335597100512646056,45110475893359959425771834543510441,45434994447018386152554990564086698,6383830012924843,52284005576271795116,50950777357238408109,37834773508040889262,49617549139278893999,138791064496,138791326641,138792375218,138789753779,138791850932,138791982005,138792244150,138793161655,138793423800,41944676733798531495709248820712377,41944914447302065171209562179834810,5120248157181329974775091893179,139867362236,139863430077,139865789374,139866051519,139866575808,42269195287456958222492404841288641,145238496194,145237447619,145239020484,145240331205,145236661190,145238627271,145238758344,145238889417,32845135911364232602289018635518647545512877108582012518384042456903229620559453524938,32845135911364232925808379445016059493605903536243732602168627989047823430853795943371,146311386060,146312958925,44218049870799285927118155486925774,152889137202164522095568,45005300166602593233,46987046731440395218,140937171923,140937237460,140937827285,140938351574,140939400151,140939793368,42593713841115384949275560861864921,142010913754,142011306971,142012093404,142013141981,142013207518,142014452703,42918232394773811676058716882441184,143085310945,143087342562,143086883811,143085048804,143084655589,143084721126,143084983271,143085179880,143085573097,143087014890,143087080427,143087211500,143087277037,43242988661935772078342186262139886,144159052783,144159970288,144158790641,144158397426,144158462963,144159577076,5318318563466990818758951769077,147384931318,147385390071,147386438648,147384996857,147385914362,147383817211,147384341500,147387094013,148459721726,148458673151]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1705159474685234721223714756907165911688156425863782403686214455308884856169340734509351802124514438720094388385043453475762511158138043516929738384957264083799345901391864850413053909429240224859218285074033672773324367947505041395074519360676992111327995850585106792540152620233053068479977164991266449623583024871852979401644058701181418209810589517838609135490025823339057930494614267739727048186889140448407988307935905571923589601957178590043603958869261966975769896949131733716798172160332686973793595122893970588706908229376659862126944480140352050439695067981813240705434170198269204343362746497095716792834393290940045375561224523847122445731829025501379971853777868812873066008229762422430752867020227844084403399503024513432754336636853730280094695940729495161782146359704249725791501733129178613819841843935769609587965771395831057669499601963411271880209059178074797305679432417101663808240118263039401423383663638691606119186447382326194591970201229760988756985018907409997627359396281063454566886019224295252744513903677706514543506961252230625868838984316835819263064411085025957058818875504430066165038367426314226788461119551583466414958819233299743368751446791397347846208329928644241554625448803456549832002283562597759473138550234145789087209808971422345407347682244935745732763792826864286053160833530066925875268267998720654553400868559973663482960209350746418487176657616931359594284057365824061791146489998915404783953131365809196432293511025293372424873441976459988026226814283608245043231474577799084927356327626541750185150183652161320054376001236384631579567579090878277878138870469929594454935068597257252408248766860066491936431446680272051401942002591033667337286668463062951939656984476397759630030922351926693231113737023616753674033018196771633512537455458667884329961731031002945973888886821338839162539548589962820948199516683071575964862071637224827091877639072242512590142322929334288375609819898633123762426955405314813470490292398288855340144676055817619153104964230661337528592267207953240275491608279907720254701916389837701032138380551704575603596338768862789322464047372043980337414283495721347631306903887046924473366037428377654458633911356720297656581806019612140345250744132400484334989887758407804594326344835542822772742206686578750645726702759606379369391853207385844381024782816306231505585542336253028658076211024594713462452256019064327389339604973286381204163908770052795567635301570939865380767564656266779107262588384832259389803464498806421120349410821775039374209220405106187131245444785838102375393051665585573156455813568081501178697643961599455418299259268984720239620202479643262145242213403873406593247053134003540225062834017542319468591777365708944841933272354022030323888322841024202548806149838873326719369479902399871690758130330558783617332185663960736414045899447955519620689271134817490844293321841999919925942004102982589872505557424717342099501808763065276557917325267403326814801379427980520281610104844210566648997816037656956829255049084229007111314217711706996819596674837229764480541076355444141672767519716451054188004384966557611828605671092896132236749808974769625947908164734612709253243062114321719186428414592320217253008418009545593188691683211759969423993053867117642662856610350263174241485412955928010510832884986380629053291093635676324756743961898910450846219556116215807914224836706318083732703482674205823269778105431739145517528200445390957202192041343575381831384144283171200053317137161379129680223194942980291858269437391077940712582253281768880087274662796305462971705742318872350717125329375208824760681507608090621511661887956830208075425390387466298099807592039841057859253119617151006277997605856620305449284)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [148457952256,148461097985,148458738690,148458935299,33573636745948881003883816850577467135503779673226564838853472110555318727511406711812,44867086978116139380684467528078341,44866710550035289767768710353130502,149533463559,149531694088,149534315529,149533791242,33816470357477097461268110398427818946927106955769802362794534193917275573456400192523,150607008780,150606222349,34059303969005313271613682327283346862164381382989599719166425212990044798812708836366,34059303969005313595133043136780758810257407810651319802951010745134638609107051254799,130540776620583760958829040155511522585983755310681636829024403616332059664,23925801871817446417,27276968179891573778,36501545289544438803,42269848960903835281478738002482196,42594367514562262008261894023058453,42918886068220688735045050043634710,43243404621879115461828206064210967,43567923175537542188611362084787224,41945350216704183943947613135672345,42594387324021037397513925176824858,43243424431337890851080237217977371,43567942984996317577863393238553628,140909039756728976638505898854232331293,111666023710775275260071113864121652254,42188976845453308407842385458304031,43162037289307330768059620097659936,42513000181990477314493308056507425,8762595218031459531729805416698914,8762595218031459531729811590747171,42269611266746657269405941041075236,120968510211652629891471774231115994149,136919246339342239578329906315002254374,42270799756893072633023721590887463,151546109225503486868511020337845113896,151545622447672999228420845602203636777,44542112777886345611356556604085290,130277974990531682693623483478663369771,44217990394058842542234905365320748,45435034065935641765066899723588653,25259109255151096878,25943819126769259567,1965936960294377591632303153,33871042882779812914,34401264526974030852492955592594483,40242836246231619887554211526120500,26349336802986328741300173281606153459038311015326550628756120451580009612081337111605,26936753373896771997326899487872054,231768110655177177597703292606453068813487638609323691464754648852753576054434623923852343,36672854840490146402280107889759288,2931508511770125558515583161401,2931578632419250345192301827130,37159692081219339868212979138925627,26936753373896771997313700248065084,32291636424574613711617968346076221,4437086614293784211702045217854,4437010451524426632295009489983,4437086614293820249297304687680,3763492480381300689683561190465,2674044787859293618926168249411,216680227991626147812073671582868935748,4753961791930654664802058638405,4753999269073784576075503768646,4912455596463784758257938601031,3941850147122770305940413682760,3307908780684068547398021354569,3307889435804919377075756274762,3307908778618033211142551573579,3704068939906147500674024936524,2733473164185317259833700914253,4952064842608042356492755145806,2931567749578026538715247285327,2931509719957967308410813944912,3248480404358026903089242707025,3248480404358026903088705836114,3347527697054273456135469601875,5051104882929962842485103203412,3565412400770423373424913290325,4575714142308998702820923479126,3288099321908733349558586053719,3288099321908679299764377228376,4753999269073820613670764811353,4753999269073820613670763238490,4575714142308998702819847902300,4575714142308980677426222142557,4753999269073820613668615754846,4199315081582879438439014732895,4199373110022220940639400629344,4199373111202938668743985861729,4912455596463820795851050587234,4912437462133768681051288769635,280485769175771770241790212776003834980,4714380351523042100809141458021,4833208089955706870690890388582,4595523598870706597417238140007,2733473164185317266431576446056,4437086614293820240499064181865,4437086614293820249297305212010,4437086614293820249295157204075,3803107770711898492090389107820,3644650234838908665829293298797,3644650234838908665829292250222,3307908780684086572791647114351,3307908780684086572792722691184,2931567749577900431328611144817,2931567749578026538715785073778,2931567749578026538715784156275,2931567748397308810611199841396,3248480404358026903089244673141,3248461060364195340917863093366,3248480403177309174984658392183,3248480404357900795702069695608,4496476307207441694694159094905,34400878289681773813847194585011323,24014927634359034497631122274653308,3644649025913053013600563106941,24015492156778941549673108507726974,26936159182022499016046890506032255,34401432955729768767786889899152512,4753998063689829875798022034561,36348603640773775629365205426771074,4437085405367964597072870511747,220668399459958907385740074008964404356,2931530272877618485211369182341,24015403004544226530929624579445894,38944613459447729001544553591248007,26936277996459205673996728802874504,38944613459448024221507326982001801,26936278003712760627722096963097738,40891863459700451058748290502497419,244597423605431251003163463579737822348,1225155437574079167382302992536310505018509,170161873905298692911489821609418298510,8511587902073826244658516742629372069970363180386204193074528949813176153412530099783686706107535,157130338340917974085266258838436898182709917422736,265862475865004575045682733644121642130,26611551472501989533895802172478611,26611551472501989515868194491077780,354244615838900883189965544579389297814,2341300877963929563555027906908830953804951,69726994941173321810749511497476600530738192945336314623181907596228323077610645703552973396445140123,24015403025096113002293316307948701,34238985495089327314007140776121502,26936753373896771997313699174061216,1644360053833649465157786344317817163551905,252563705030931376126233574522846287011,269067353385895794250960729578403685784645455681212017206547680589418126605483857417770149,1211817838318193483099810375587348073712807992580977098709849138472048294849227251449314992670180063483049,354247131342993247830427383323773179051,33270094733350512919362057398458874723650087683199479388815111603264036779824246068397,2814898823222011153470953464510555282019502,265863855375867962913309200399693517999,372203474579307724337596985681841820849,3479275619725248328983523385117586881175983283,244591987919657472651178308204752180404,40242836263157024156074383848740021,38944762012251852933385782236812470,22124778551110341348574375228791738335199925435,1341079759840499971006083916684386130050996685400183996,38944762012252443301271329313920189,1295921545229778124981099830452554021213374,2874788520043643710325391624171279861748927,157122042436485520159703673733862617460938336801984,58464347726363382975652950933218782862346140587202,2341268975356205881830385713793776831861955,329669314667782341296265610299314705604,34887626399937359663845067264857292,3451292825472219281187134125832503270811553474445175419532530640753897,2613538739826554217584541490837298904569066,10986125390056506204159271931894597135610530415740040254818,36348603708474949747403141386605926,3763633938869511260075741549938,11106996269622736188692412989505409056604820851,3644650234838800511252675728758,41378641290188386404907991969535353,26773880095735248403402004212553085,41378651200962255605644567039120767,41378641290188386404914592797889920,334986226591506927531586890074628560257,169496772654143899842582415267150435732,169496772654143899842582415267150435755,11374735864485862010947349646366375179130246609,571203542558132592495741908710803999553836720490904834378916596920913869201601962848447790134329394435568,1039012195198928981224026300052434391432219373446206704036545401076670723791289062286054299123,1039012195381054185346949338384050505641605123137791896149817417392938566369102540276856428020,8511587904561595886362208980042141742617886285440945770688207208355306232838944729209059115701750,38944762048524497642419495325668856,36348613619248819020208302120736251,41378651200962698327502338215843325,26936109645077081523396694264649214,26611551471292768566375994720818687]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 10245610362251958151960279559575653348836568990489875606397605148899235212117347393767852201118934588606212140120023990808839098133704309351478177364908373669621925973665272580973447861533115380543268060647708633354087490788305120461810101062741393958515125154899699717644889278672335935494950773557891588006805438547919940278917198136303262092717422104988677355255186004605858526937653628508638267540901389557163422259416367666414360259247917477793993662157042871500707249997175403389356997144370325990527133659385493900173657510486477583836572480727880839130895558824479434687502953372732307350313697756410627752628597679508337827780791780835548268109252416092994694040132100518283925075377016079153558117100598240236989839389425133506177414496538784065205312129504327784586490642242467717186571934874715333027075447591687154709588270629800589475307624146758295031535963299989136466857739371985290405786837444729318940025266027021734593695061368155117218197436172302195443610576413521737849920590470420299054993587073060360284415099093493790006889052904614598313058624258959209914041633531276069489688661385645028116263837630423471165796700306472509870076998100902297718133346248981869132755442471090069357837420649829526201017677285665131559251123805651667663351521668499752965997191730859063147348044756179816228285697335799368881039445667609753104541540791773798009134154885865221697336865779040838213801165717185904681202912631425438381401615987817886085115693986816515162294860328362319797174224580987373689353434991804223526255225530721697288348838066734332260613046544435087904884622092990457498990004434396893216145937172445581649890028561715707237064135783688230161537858059640063075739807116852305687136675429865407035356387824099156044526576980287152071595640387261304577779069645495294943651757249464280746690761123215626360195285095302108844212545520783575006180905902802864713235069356244492646118445632280632678097059124853162908453725751375209341688035995133375006869774480765498777526860556163946058482629776643274683466567899612137328128929611492461541098879297557586586574725722022925061711334641592335560180654679989968421917127213003377861145915107892001243023138305979308883779998711419985844267333169965161677009215595377168562858050065114850000203391849504941282296236493737945799284811141499137022682370675357979868460659366956088873060669332930476757551339434923006988046136639225833724515229119079573657234035145134041565501740660643845240347583354527180128567261198778683412517963409274505664564110969743487817695474653982984987883854643209045546037403491269493152897352743838807350702345989895434787640969159615454143177870749565304892218451739769654455676375487459176707251814473546356701889726697305246613237366750166579752456294717879565499763418340739807272330931333498611265813473827667222509509082525663084469960215666655878896943633845963146833887299508258294744774945454857923965489456529572551259307573314553577247957998256756939527590903271795964007847803411912613812404164737033469134141280190995428850417103407000357024148700849945916668796633737396315958635639466256128180480402159623748914656988759030082349199627221038545906746783470490110039083838871338477773436772422384137283194362463600553066728297802148747694900717066113867438730881793681279554440449789729507807701278920375669033318870027848905038904841035115107710499735921260846340916658580508885479355916592323882598171176068724970862639667180942453417650678596150919750941730168342289655049887895141500868439304087170002604899813686149463228265662391775087346144971399548853908470141057846599616692890)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [26611383109028836191610010159289857,334986226650931676194744017943636219395,38944762048524497642430492320994821,8141604095638547892120304075643675190909192072249525736971,279013818114091526321059285625105349140339326986437680768503287001221028762340973715297805,297767842768958861700448934284258973329,27867046875035802181577258308780792295334736011172625078960858689091881200015449167506,204715715834672574343773432228915320467,265862475865002155865607695309296113306,5796875657426907450951078237463331395958005075094115221797456727774944,204715715923870747649659740058528388833,11106822023785658892216962400896255718054434574,1039013191181097849941109957472593041519347246231695317835331155113617036621066707725109532491,34238985495089327422093531833014092,275035232222813233183816227639930782419535677780058899028979575186075752786240706711033678,372203474559489802933572223882201470804,27748455804794756830026510030837590,751327671079381300143742187551609514912241527158019927,2373971972710146969380657909356829996652376,36348613619248819002193903611189082,34401264547527393225536329593558875,24014927634359181999515117696554845,36348613619248819020208301852235614,36348613619248819020188510105638751,269408099156990343750078204944663368059641247310124896,3666789717468756055520180534594975302442822852179804280407148453795684,2931567749430452586125570873190,2373973971095984761285114265297955621312359,24015403004543931401038843735185256,2236792334558610123884165427720833044524639067239143824966216846588094168556182268127405840233,36348603708474949747400941826479980,364893288519859483262943973452960307054,29856826164950110498593756398720879,29856826164950110480508988338771825,38944762048520955777469957113124722,2901980534962489597410538748409165874567027,297767842154857183824535649307485181812,1677031148742581783494218562261638558914421,36348613619257083251618719209002871,2931530272730134617810258925449,334986226591506925170187438473491519375,107672989922924603427946649144337168615704443799778809363175314,329669314529129430118501833881687594899,3248480404210543035688134416276,180786690857339584945564070951157766037,36348613611995263976402144514283415,22068687851214777970012093631698840,13470597561005256487898437153726482998486308761,3248480403915305045320213469171,1039013191181001509110079273640859486566016505814469457472854768968905169790471956034077431796,348928272010818129802198241841128773622,1039013191181001509110079273640859486566016510929992807964428637563497710748821219374555830270,69726994941174813719735487638578942474931199970256650380992431449460547010857607612891077664814766079]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1879742685714521325288682988664246532160591133495316238355024100588738600916738610452076408240089516180330219456773841795744780115999782570327241205748251390718015691331013656321558499846603513662003030152100647821301594553510383251808256339559659079408970959458744138553590109552036218594417375157078967909721458430269396096843495197346567273846851682551967763744263840180884953079879286289597678691242240863255996345165129870053196396635690414909269385641008200384930864242673672673625641071036666238781386232719911443388042856864844555749012078375652421514388857019553019356728770235404473444580386398123989425687722436672402726154759670512859269669732037421009827396814103240469517791461513154100555096985045556532051019029128519826719799780906288926948858114018384318229247761025230677559910888080785372655738297891946564402206274927294251974293918109423808911419602824420599974989829151467052015467694386114158499117972743935726816397829911397762346254461552019400405865353711515500166016306687073699667464290519930896460807416294437392856481051118548129215540544275653027934611236262914229966481426374986736314425204430040602150552535659505930737958426636881765422251669130956818434059360098902408045454254165741936893818757987909999025052596593193259861397691181447364797908035739164344674923007076252037704492305853147093842794149878513301080292191412787987901090641247056377285531866022380783279036798041296275027389974723592182591159127106514042482978258355740636279249930313705993231842085508282176656390419526614118851962759188689050028951813123054101374621464328404200470384053684365294016025232998754164317027337576073283829238389086167506536132561146130968452768833058918270347583832386325149402149664815425560361987894887279605608935380177677766999463705103839401946709330412147592392349185678061448804326223879869912453463171319013438180596249774975552176820652045703255619723315346750227889191299467869164677598900075162109660671076297258169448027182504870938439570209244196785986056299191504658413539150563196842863076348828356347063971645509382548330419026169849555555464147647020592935525905556701184131767809978180199965113057242962936632332090413170944063139975590496071150079372116507409431770933663802926439206886020827059695212602932249839168749903183733272459755901759226383719844594671781607940451908608322975886838983563485204456652922539526177590411019748816658899114540910683775082218494288387087914785640488401281835225829408499500132703982330873990621664336620871497495326831058582325380400879576888905912055826582848178476121350262705549865934979431724249649726726743139932065562888357647621481110034677216694849703523064994816026295297070519320178367264755394323365038211850698487708571390919096095554748910584763864061840137773416740996726987737046653761678173852831487335782842388271201853821424781790914286895823700990657571688922945767192724892988030769078458206291543556887158430064959065613483891555698011604714746644792755752649782856433978025065693485786415337451049434)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [126832664939087098280038973833112730293703186744930353695416841915149556823113493077137425,40242836263157024156074383580239890,3049094187148236516265884678856758157973523,30830520495764334128664042811562004,3248480404358008888690196355095,2297739421088169939501042668207129659283480,4575714142308998702820919318555,88324216864,39593640672917150180254835660724258,353583896776798888393265819896591226922,1030085803425866628615685380141,244591987771101040273507575079801886769,334986226650931677965955710391947106354,32846217878076470956294594060611750411195951970518775462237380565733829677621634832435,138253991962742876746046859520825104437,225985959905795665316196373805097719863,571202994944366612275851183838920046680005797805399227868960530315398576472465564600921204732361316931641,137187072058,354245183993966258135752028319805184060,2814898825899734948486219871193763530479677,26449272401930184010181749831211070,289791500574969112473386972039515609153,446104400660633770826766402,269408099157023010857464874322448136472502234062624838,362234832558000212017263669949102102600,285803329829580036330057194135986018380,29856826164950110480566163481204816,4437085413632196007489959270481,334986226591504509679803576414528870482,200727545634048443732645679314963470432,3644650234838908665820970752098,334986226591506925170187458264700819555,2989209807968922211905000851186354768156772,24015403000916416018380011912566894,26611551471292030570492455897831536,180786690857339584946068513695331817585,1851276984359812158903595012172658842048627,22068687852419423748623281525495925,24014917728420868575359661779753078,329668746621658110463587248389175548025,5138008103360318265636802573354339377956354521943345792713118907303948457463531978119752751720124099428718719,281815159054502161532197105640876185730,24016086405474498940258565040117892,289786957275600183955413390601866614917,30830530399283615249872344632400006,329669314529122173022133540928552867975,26936109645077081469344695127152776,27098388727737259745465289083918475,40242836263157024156127160138373269,200728924847881181770702995869718222998,24015095995414188626730668753361047,252563705030939839788697532302248220824,2700778631159290431109806842722149849274526,334986226650931677965451300636611844256,40242836246231619959664587495086241,40242836263157024156133766066608290,28959798126912774783969455631369021680321089858139453559665003169570014860443378948259,26611551472501694331934220267067556,28292005695212057812219640210748665626646440259927208430756182721283395503461160622245,3288119872614595078127415236778,24989711416483701102559725712349356,344805887039305541485336057290086385125117593548881008508156887766089284141010204623516569486123820801936212906580147,24014927634358739277657348667316406,354245183993957794326849152608494524601,180789044280397931634582743388680100027,5138008103360318265636802573354339377956354521943345792713118907303943012945661233210490348641807676230179006,24014897915335315691232747059419328,41378651200962255605622568215615681,27098200556015585089220392424806595,29856826167367962083766625080088775,348267877318712142683245419468543039692,29856826167367962137818616701556941,30830520495764333570149508827224271,334986226650931677965451300632585312467,69726994941173321810749511497476600530738192945336314623181907596228323077610645703552973396445141204,34401432944848993723449451261204693,206045106079863439670147300489048037590,34400878286055291574972672421107929,5138008103360318265636802573354339377956354521943345792713118907303943012945661243116428514347906351658801372,4199393661761154389335370635486,354245183993957793293813470082250152160,41468604950067456088297,4199393671353677495840957208813,24015403004542750683273349849848046,26611551472500956462171267321207023,196739779833645886687998519554443843826,5138008103360318265636802573354339377956354521943345792713118907303943018262897913169596956543646604239935731,2931567749135250637747737106676,204715715834672573900997489475398572277,29857420400348812579478538015906038,37971087502988172222401559665481975,22068687851210498055109441380161785,311059149052260074369877943639727544570,329669314667782337754148404206656461052,22124778662765006216658684368959953019809995012,285803330275256584802972368088396667141,24015403025095965428340726094665992,329669314529122173021809283954405447945,2700778631646068291820592621434194481289482,2700778631646068291820592459300206359779597,13069936163378770966076788507595335914887965557134668863758,36348613544294975410161736666749200,1039012195077371367756166594559249520260054099168237816537418084693991229664615490696250824977,2901971893439053865579837921443282954590483,40242836246230734389795478748698900,334986226591490001536878406972133349653,40891873363221060489669272447752472,24015403025095670316473141196265754,38944762031595994230822947792099611,38944762012252295673268945161787676,281815158925738261787795402014312208669,334985658654310538347041256861419182366,2177923469780758495919401224712934495099171,157130338079581116289985518898565199675111931025701,34888270128757788061640817137621287,40242836246231324739686416377223464,40242836246231324739686415571917097,2896650335486922270927977336381814061734186,329669314667782341886867595063940651309,1644360053833817841928238240636792016902446,40242826342710420034693485685020976,4753998062509238274873430645041,4912447133983083493446827645235,22124517209599111930889837118966118070140541240,265862475835275876673440246468148992314,26611551471292030678585444024490299,354244615838900884223001227105633671484,38944752128075679929761952311548221,4753998060147964961446329063743,334986226650931677965631449019753175361,3248491284542811467755845097795,41378651200962255371417799433361732,4753999269073820598275452967238,351586728002387962581041538487933835592,334986226591506929155026502343768938825,37484418617267437644061476641085772,204715716399240931513455381269547981136,42269383506330724898931301593291090,2814891514334511264904423498508034680887635,275037782020220156160551654012731531399004796556834360638705826008416954236696830566472041,200727545010051708318298544116743772522,43833319174157359094123,33512928343066827293936945479822927770693829132578794844773181736368701811166109145463,18457990515594588721193368478926557066752012523964511340120586384196428423351578823673462713129336,26936109651121710621469832621758843,186104251986504738041974677508349729148,135574624637,2177924133907869592566920800272141586536830,22068687892318255800852101250423169,359054658098656165780101509,4039058779649957160604652488733554323584599291555694675835718076606265923181386119,8220564313897377894582253993402709460939081123419733215221490630328106493039591783645646389525326397201029514,359086538053597608091556238,129132173711,54455112777958980426128,1426203646406363384273394833809,21905774902143333542426947486849426,32291636405231357677767748917238163,36835133924361464071286379633547668,36835133924360283479665662222244245,3288105366537777359709937375639,4437010451524300507314308258206,4437086614293658086721343986079,24016086405474351366305971874011552,2931508511770089520916028692897,3644632100508784434046025898402,5138008103360318265636802573354339377956354521943345792713118907303948457463531978119752751720128500159584675,5138008103360318265636802573354339377956354521943345792713118907303948457463531978119752751684095302409755044,5138008103360318265636802573354339377956354521943345792713118907303948457463531978119751275944569405645625765,5138008103360318265636802573354339377956354521943345792713118907303888565107118588572862169848764510398159270,5138008103360318265636802573354339377956354521943345792713118907303943018262897913169596956543615815230003623,29856974723800044120025480812861864,32453915507237153225034192329906601,5199430377267353556949168986538,5239044458524485725745940961707,5199432795414176724581936765356,5546268806876909395149768038829,5149944211604387308210647144878,5318275039185573230972252690863,5278660957928441062175480715696,5159874335076400882013458012595,5120204632899912386988392815028,5437269626206829298261298420149,5159816296010221388152397011382,5318272621038750063339484912055,5278658539781617894542712936888,4753998063689829893392087128505,40891863459698680045194426265115066,5051103673118555368540612794813,4753998063689829904389082454462,22150193853620045643061903034161599,4912454387537965128235332671936,197398795728060430382278419822793562561,14117706023077357477015465885833666,265862475855098636879760462186579237315,265863855375866753692341680591165987268,13630928192589717386840730244356549,17200315324233431874622006917044678,15903073118961387047561460385585607,13630472548438563328977626747607496,1039012195381069034777878903254000357695861712154895003990891020367112668969983520766107752906,180786690887050145741343654714395564491,22124778550444591377269651226605995131755993548,8511587902074554841833025477044339520265963350364423602925000433725920116649115321001659629738446,19983776343622017019636671540078572498660530640,163706025371154781616953599482190788302644208736721,147926982216576352917457321238689950404395305990550191134231634657245574914532548383611099252016978386,1341079759528382104999911124495223493215132172071475667,993848156205877428237179536917616913653569662451259860,150108592576139749552474022880029976097262122484552154706017346815069210647943374522891944246858127829,32886730854124797821054468377034102546341315058134,157130338340921962499440171194290743612240146373079,447606166683197760683615782468577704922341420401486074406953392601,5796875657426907450951078237463331395957985266844560836098429167081946,48552154674371923909083,43829788191502278695388,330041766593454182076881373,27422946905149825990960749471701470,37159692092101738298115086899845599,26773830569670458164952863059581408,8762595218031459423623622881810913,8762981469831269181649889574099426,42512980422099431470921939364714979,43162017529416284924488251405867492,41945072953197184699051416328706533,43567665721489318332967196431587814,43161958108293513674419926818986471,44866710550036913135296989395786216,219331625674938512720687923119402359273,15482488203032746631263430771500093275459644785586300801733541514796195476414141995498,36348603713315375554471914755856875,1355813235325397813991328400059358585297388,108522919801741018075508028257556888945454500387309,2236876382549991678910497874238677322332384785659948855091631185113486853624117557229669226990,1604372926958157698836743419768482128931013011853154799,44045426392711730179840097079512999902186437668224526512033761622310832699188818428255517133728212045541333303788237477747184,13046170502201543743410023302569245081415803335084165143025,26611363294734209913816903898601972,26611640600556564756721445286189558,1617171362715355957132007454305788330547708,23371785381326924665156678481329980860644432382,23773024542413607366467228350052827304711789055]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 348031832994196433136527332885021874565157345588136871081785686242688197782996944720299688869793492056185687209390725569068301586813767108561975016587951982040376144052844660863645131012923888065936238474964898226520620760136969882421543417653089952720995805295411466226808316714450580939459398000666340480050156522841926001905910892541589843701604596996919356783127437370176810399143608537156966929220467130561559157546268475523582417415702008176338325699320727383762884177028205626856082615777878642122919221962612396987561712004648234386822392961153849121060279890337658598468263966241085312271986761731720883097361341030244528306115329199629491391004932834871958083462196075530372077761674249197967142932147341356909957241718207467969644950448493542251104965736527571731752250203161067369589916010892665893759979920683740835257373765210600272915933080062463758316958066376661713845803328416927085772480509952238761311150313276033746702016634254882056325660884893482370283609171959747855988203332848958188724402605057708036632423015420869591784352611079676531006462392184652035982545800256632929012534051051669535088750487944778064243210201646281659108955182539923811768133325838022926342914154780030165534077945951494902844602220481405122151551484007736426875684357144982841872343531861212904334606355525094746235090148590783519425556901087485453356603304087304446073760996117441394907053358709216077237806453692398635115408836761783528255766336997034991079321673688194475786202779939534492615087828956511231282834981549419921352364099915681949022854467533275257345681640721054429765387170676396163384957091055169948538680774531368389448087858639613411935232441448898515463385324893176447493660699431040668867240401492612978994616015156423724484204452095437690061643202281197491225081636690027826886757601714214629137645902930982980569304637156427022221884395163713741739695916002048849772354372089125434397552203639533322501066122750711844198932752263300733611442367524950922317179764151868619904813352808726810393599121175191379504843216869024894378724804846159695056448658060842247506938619737113206628630364658901892729264623501975298725852497864009306251918402585988670113367727082012925191122540988106254086312808308906938096111327508667016506367283716230283577914917621271886355503624266799775083491745641814673641423687658537424344274431625549465864627537436058689989516042778347732055713778544330907113629111514591198743377432926229090322021473463924186238509027976048185361949545396606903084443221737812005865869135085914352235897307728323470887240275445535092345173335648003344487191858800914986274141108270585578807767129012807160009438795404525025096089994915780676137494566049557550732684767629330607825890890607796663773404649998841623368611375452967472598871996154258392006344617295617559165146073847970232755495934163291114785973621731014763815381187214481749396009668908685765566992068414803231573043635644870243439075556857816656461416537759026658610675359562389649059848389716452343498879262183201038810682694985280803169678866287300763103277684809119566974838060775344427864385313755781664631892740652729205197315514622361183697830011212372699781080636481132854924502142603134972053204469666627567264286308045346748208527103269056402422779797162428958774970448714478073319251042072081907454592122842378017167574420260325097732498772768085573992458643544856962449601444808665905832365360528102664997635829912628341400104997028942728501867802990168620584200965703553376870015949845160268560156326453841065005428283953501499676693088015018822673547562055517105010688072575707400023464655971698545823449371207638853302482722541310776673294236541133070440415573769387240289899667598191830986112028762407856086525853532271436072400571254925399456555727366441504497281093007431870542843613357335315342519280683521439144032528669735487281539425774422431750495141734642374846756186353592060411568025614589829190110371537545433035111211615555643094598581)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [26936159162678652884555691091958286,34401264581377316174745946485430799,43242770778445114142980012639427088,36348465030176330114072247071152657,180786690887057399443330880924664699410,37159692092101738279995128829876758,4714380351523042100796253968919,4595523598870706588606110538264,36672854840489556052283616873847321,26936753379942138965162995085646362,44866235179851278362115325508885019,40242766921589124758391021220960797,34401264526974473574346326309706279,40242826342711010330506043954993704,3288119873500074831258585700906,103855923787076273897337322015237026522040111770410638260640301,1595471651057511637145781069908116348316134054427728430,24015403004543193477223899436587568,36348603698803543262541502466759217,343610791872621556206735088097146542647,1287202231928277182200142455520274339261030427176409658,4437085405367838472092169280060,38944762048520955777467745472911936,3941850151993125098955074542147,46826839860912812063313981053240055565891581807296740111019423046132308549,42269779656819868514500850775104070,329669314529129426576726971729453685319,1595404420867097256681728889255074673556724579534215755,89397959245,26937228762215408566947270730750542,1211817838318193483099810375587348073712807992179144492964709386431176955148426679935017391475116092070479,343611846874858987872655140025574595154,334986226650931673685770582966497188435,30343732755711160109342233055566420,26611551472501989533882590584609365,40242836263157024138059985339193942,63583037897035274680561250465257263905984865671770,19180029382980763326010922409612572752151485019,354245508581859067495933253064964872798,69726994941174813719735488544419468339653489753411795678339279507869423354406099450586255662861687393,602320558594255305399348326478989270433461590326970574869105515109,334986226591504511303081021705903938151,265863855375867962913309200400767261288,38944762012252738449176508129876585,40242766921588977184368063338158698,1617090934604280949211939098245918508554863,38944762012251852897356972601285244,6670228798411354295501745248249089763760267745608138332797,26611551472500808888218682208197248,5138008103360318265636802573354339377956354521943345792713118907303948457463531978131843928557798041795533442,32845135913176134685098425106341229962822061187156823868541277638633651467435606710916,196739779833645886687998519554444139141,1486468370563103889895195782924636499581575,3564774382133910024149705611538325383746507655398067748993182107457743471928318601,3683345481512921808263442300187221801388256119695683686569586673481846516679613067,40242836246231324793692236832840332,244591987909753951450929009756028115598,128514531287773270182608356053982450371407044773169819648133573960920891310450482317690146743177878159,2744207168724452118982367041917144436316817,40288013329350044785298,140321106436209901620195364195760228857950160951955,140321106430764054521464563864473331331981589224084,42090562382727727232096686680918748184218456243759888733905870088633945817989092507401642498273232989082334894741,2941563158437869562961677032092,2991094064390740015298436864676,3742631031202427700320310644511670010209130351844491655357788956493898039055260326,17201286002218911280770969779346087,163707095725272496357966734084392388259893162187434,5051103673118429267748898937516,2814859608156459497404104178200084538825389,829419474954409802416448413734490844494884033455875334750361885364,5138008103360318265636802573354339377956354521943345792713118907303943018262897913169596956543615817645922998,44542449573744375997458735486311095,17201266187924727652883608269265594,2783106833409340887774589131452,2297891166231496493352251136702,45600675622578395650754,42269215117471162128203851665414851,18057492946359418028847734913970117000072315532218272177702943837664017417579238408106975419603653,36348603679460730148707435671460550,36348544258338844324355649970379463,38944762041267400769710189517478600,3248480404210434936088977513162,269067353385895796128222252641094395056418830684523089783507906567140734297072947042884299,181246186838042025835265389590622608872914285927116,289791500822561956476607513468725762765,350923493178663382704348382329758358223,191421813670335937805569976023244348120,206045106079863440555609041424758807258,343614686788598934088823109398081641179,2941454345225658593522458630877,30173966184553855129774758513636309048879567704885320676662800393512236228402291841762,36429733337224496290803960713222885,298441542800985743238490800279943420647,33512928343066827293936945078186517372649149920736477078715943545030909894553169730280,36348613544294532688310568200706793,63734730821087236968312923907245314340100369120871298661671345712823654184105379789656782070005492755060349115114,338973910638288843731310175021873175278,2099763927886437872923593251571,165508358816966951891057419958355499766,49585583558319306593871242442348553061025391041519260767709461216274848506,36348613619248819002176310619413244,2341312180296284739086411122333524329667325,25111423198109535113332885581654124277511383157483258131880704,1529978646076055321957495859084146369469187,338973910638288843288642360448372382468,2902094853357657266989951594485163613297415,3268295909090913988742438034184,330047521977629370054974217,273045939277179518013931146198454102885046433600520357829029719487831421100420512240540428,3248457433439234608620227500813,3248491284247627533779473308430,40242826342711010330433475649772303,13247584645229734153762334567582472138498611984,40891804018024022179603245971544850,1486422505706640579242003248976725815696147,12176626154795051332668706152730938012759857940,2853001145181509357330412474021979701615382,1592550110132024382740481360176909799977499658362657559,904041079178468957027499746278451503659484231619582744,106874228849822230102756094723715308847542575178617524737874713,53119277687876075253037837443834390092680358835270498683952673618860088090,2060145019929749903983484869403,204715715834671364975213941032007899932,41378651200960041708103350944766750,539746387153924150805006531880291308184850249113023757987965147937,350926333013140101358080030046031256354,15482488215698279764677641884776592404906572536220714043702960931749525117607303617323,12533438077971378964404104006638171305441073965,170161873746808509400434311102721366833,38944762048520955651366955906538291,680633860837907818989672339316824378448693,36663613475681846271812945831373013539505639246025000904132392460279192375,980554908393378670689491458874,36429743257668148554839500790963004,36835133924360283479665666785647421,4679299420635788317203837052470342539699635996131013793014247554049239939197811067757917725205722853711911744,140912772126152476445967750501308439362,24502874109260193320870701507386181,140912934385429305659331146477365238599,4922357900767563415866037640010,20690355645787014686121191260035916,329669233399483760923632574006180617037,4575734694490635975088954448718,1023782637246374174374468139226923248000974142375566161,2232718760293605857153109853521120078834984986908847674102535353053961672943489294669830331223,341258444614200913996833975057638725687079334980983640,26936109643867417779956117622102874,140911798570491501165787385638741744476,8762912169371864912962428359252830,36429743257668148644911480451046241,343613469487408930241038062815040084836,227315350190570389196951915093632981862,1069699889406013868998261840745,180781498580257865092398186884493482858,343615579006593158382684746884321713003,36348613544294532526174381055449967,343612495882255743783493773517729799025,22392612131991309025996220290669426,32291636445128713828308099138689907,3683345481512921768771332826371619025969464144304960824502599741338997785850452852,5376638963954068625468761850526489245872367879421939271488496291785990319725197562042909806363307134465494788060087425909,1552867664385369772896907039479434742729005787981193684124205404531307879694949313444463888611086156519933234751900807669225384680314,5138008103360318265636802573354339377956354521943345792713118907303948457463531978131843928341625259681749884,24015393153007870083274670648597374,104211184899235423679049420533068016946675838280842761505550259587185371747258114143714448352029824879306690265416848032984579015512997075842,2466266728938290778435472235413,285804709201811064316636008327815830422,40891863459698680045194425459809176,169496124003323447108306287448609430425,13634588975388199043094391367419139333993302822670820973469,26611551471291883068604057329114014,3288099321908715335158465960864,4575714142308980677426217982881,627198254804726350785742501630168381098187807854412328212050647864250856072468412255959271458627964214179,36429733326342539663833956932295590,107065778460608850265677198616495065101089477778196250826480552,3356908326353877129720870893539750319721057126119787799889913158867881,196745946963896030100434621387374107564,1039012195623902646308745442533936969054672466837444989694795845678202824971957292828198345645,3307908780684068553995091123118,4679299420636222197725116805473577584286734294901451317778973439712776016258952641826128477146532904769264561,3248480403915251002112605723570,3248459852176353591022632311732,2177945404801116462586411520497713007827895,169496773119658926033302304993838635960,2341268976410901087159471533793017685515193,312388539069637331913352153700063976379,159521964067179985473116063627486206910,30830530399282434243902862874024896,4753999269073784576075235335105,278644593320595867425281739901218278747926050733860478624069801983688388484035,38944762012252295673273344548936644,126832543455554328969759011520149659690460522098664828764026385444359765447320414713912294,573444380925672787217311463122953752644945099634517878268764931554476219134860899208531603463205093678065,315254382392009685630476084971447623828419819235490373674383886223644031848387846850676600880226007402054758473440255]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 77701893567299931392949408929822081534437560072416036806376793610157592691282512822012936802178975302554038801411322678425222939912475832009319680035334914987096437588182966411321425743715666899828671765717422472518767718999515982287065718323261086617557326239434553536663324609258448435061610935606798863387556609807837317816218495775351104299460811979051054658150787338587948303475122678833592701518637373524309992385057539114241462107319487340887586871165696285226028477814487475480157704726695138876069873555765879428810597988012477300377841242762886269856235574994787068750159972203499261987921958801401242423002991562640753630653390751816942264517240282793963706379461489070745841032678830380552078281705337856380434684080915287620926750455264666557502448317191569730941476329641287646328553069528130995657025001103152691805200792821247181866342719636174437072586517290525762865485643996605622894596764706747899421677440805580649350127530025672208930257941389952780340924578134551970848810055557791874125596082136754056381591480536326445235795674895470604732502388200917355376676736105962517322974156113166195729405705991007635813945938021154969048823928868627654323790402123806840920119532108350764492997300181699214070427357978414635019945147092137781135748081167278198201496598784369006007752683689488956863152273959773541007344216660334712027044110307600029519403127972483370490584986415831382586147142764640645040482552304827329456521902694630227839894473909292446012289749391088865552124427331890332444660719282674128196670267840946349903744837897084108008813106302528489623111647053229017167145525578940703811504996540305336078159462081291965128909120927305841086534129661358575175339319738899212572077430026225788565044926098677254312017537971011675663680450235119898670601850525017726457657896113727948004718484951462449198673959331385849108125003526352632455357486487684650668029228951648627981553223860199513855326072799760657947515708063728083950970251575446617719454478207021920672787242403905899271891150425488174543384996328899961617288386989155687850935769594979723841393973406913276880588878269621286730444613036162819591518176425924563362135228619916996876006281691578912759557194161889855429918138071653864499135663415572154710715898416455196515243284123951008442721313525059294811548742298178986127252915331938468832256346980124643882479188080492009272063070880047163308169936459615934402713027198190596456256817829797981988074424439487659020351856722988333541922166563989126051251950214706097473709805190178553707944496533668704050285382444316406157379387641077655943661564095028862167948529088638469317901347310469588056258354504960036754653620929679748752934254791104220943160926498141620932378983992435316150604988742864960190196343892386437375467706006292531779217258979444834579671512689749303062949126575885683896577833543938344856622019977876521018958850455227742101523711896218946509379489523697914596535650545016793927624402058568155525853362086390628742329116704761872407034832513632626156669436253307431907409568389300314421472482523401782165990289142633294025763339050338457942460884876623865862750689778603767949021995082977611475730402544096258965355603714870190609339379628296861234597183879940524583102521074742418407584654056765597545805907130716095110854504232595311639768728921400257239427886639609716646333682713989594000799284347704177723648099956384613755785009549884883082265731182076378044209578462978063285855452776956694977150567040241079174219011902570241959743194636916350294465832819201180096404784245701378015602987045351593548036828918544141148833638663537204389913226130987333312192695448303740030715099510969621411588664745496049983057789101097801277136722100878755182997541487272685)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [43242790587904332164017820275023169,3387302585072822131430645243302,32373003811553373743090384714702247,8511596062155553586717572771615482196126492641130048043707032823745653945676415286110928127499713,44542360425140865439895876733672899,4753999269073712498677369445828,27423036036831769076487460338376134,188999343707144116743119597373214541689486685843148447674699300625439257317818157270048201,285804709439495551859429021114890132939,27098388747080072859314760584732108,22068687851214777970012095779478990,26611551490636024528170818059115983,69726928093794752475079490214711919760742895239916897933222720985766427772240768676403808132314602960,3248480404210452950499029425618,40891873363221060489675868712213972,334986226650931677818183599426451021269,36348613544294975211974764958096855,26936753373896624423361110571654617,26936753373896624423361109497650651,134470283023916752339606839867814281903061489425887,157130338433474777887761520900474791404150870941153,40242766921589124632175881371557346,26936109630568790988305223232167395,3320379804352449236725863482509539437177266873431034553630075318131730292236623335,200727545039799747142255444528862797288,332938478445526740800077446717498416771952582176055690476003675708863262334446,92809696371537385252465391826952038285651376685542272642063857,38944762048520955651369154930253298,42188273677377107017626805135154675,29856826164950110480574959842729460,244588093548449881908465631495605100021,12163081967999850467243614028227262763330612946048582688249,11770990589345520778158051133832090484099959744360519998970,112498021908509621475820009055347863115289884623480265897680381,26611551471292030678585439728967166,24015403000916268444427422236155391]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1783235517394633272794157032998563045740103134185133237885154816397967074766252851200950526886123588470547272697710695240494324176237804854685412837177548940483360281363387106799398908109568348898264337324002765120747687054317605172316948933424313784748486943920652993753111808694069147612836901445876081307211041459685062347400449617474398882959953010213911426113126880413721424105573064666404874800626853203170556200435924483352731807850161780826179013279278322500942286310783560008696680673723972062143656401375498361006517663619462578337391037945744340030043122915249895262032932343685132877438345291125110750886805558829538394973102475879380044111352380064578579016753705089630622259528878851936585111123657892332160165469518603740535188832385385963724163701737899565572847555824228649189089842511284254877347048890895791200636833093549984784060142558391212971322171830926997498315072188098859854501130989031075684173206209264515656863099564097393110619909097705984441277673503575899125025927229039278453523846620358131384463541867285361836095851240861177204602100927373171500564911469873189099276368050434458160278793703304185195048268717764709245186655248164792781869666037137001679302073001464583857805782931636754026047721144341531883496047546967855630702545835549757232764095984624256867203601708305676451902505717318628575883355022436350491018910593252793025668433515041453038991875831847390943014211920160687512410390026361919844714193801258313743507617738609741099912537465695034335929608743167754576177575886392366045325319828397315555191847737258734430395327870241818955575852640045248463236847458933547730332852539060768812554635335002565212506824501882170086197721582456444418817498548761629285590358196116358293831888899364652165113785549848757494451209041682103633797121964261161859634470666114545100004629203876570898472748817009601477122244683449255179944980227235485234579051860243119027627951044384885444235370919212014624777063057683531596625843645019155244169034815503425251826580979185830497303649190287254130394413864591768872120726867476861393909076692555187774543143515932723625115833803484851443540170254701859737634367843995943629011623726610001571106002096510277062225331253684655727978711681017779326658861967430579531163962307720549822388137710309634502931095379052440277173144345452154860025330023876383552246753288453755843895768671039008901263808918257353441452031696455533947384601467445440394504518249166325814145716171596516648605695932280391384349172857299388155842518870354418164756828748562514475187874392592814526405417564171208705340644083282517616136520255525832356941883558502904764742433481725743751292419445636298152888197952294523253722033631565719363731923225239808399432407987953442060757658787473987953161413416076539430004070227309623698959812437032290817592838255241265696425908897510356356125620214359692588513370796849208134843286122779909772)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [206045106079863439670147307086117805569,34014232647260450506971616765847073281657789413167633436292456676602256900,12721091906644949179571462467415529412436015415141938660345490672263839324616469011683892621097390732337242464040142582151437868104523269,29856826167367962137818615896120838,26936109651121710567420040023547401,121319354978374359577964099074269142554329829449228,1807694919825183767268497808674214804626957,7549614500735505621528542875798604100841877822919458419154095506365967,34401432941222658986463332766326288,334986226650931676047007867593627016722,180786690857339584946068480707029900819,285804709479109633116561196501484117524,329669314529122175530890734953051889173,3307912409379988781548408610326,26936258217225494326579274665303576,343615579333458902830439810956124036633,362783067045758186333154098709461381230946417780771330129846328407316791467547,354245508532341465924518042068999904796,8826045708500474747896593466700549811674730212455355930863012304434435133264914038509377430156048035022478887,2814902813746090523622507485805807757532715,42269690552945876025491641313926704,239230509006131642041235101524903165620455533537604915140585043126767770733111106803113530,151207858303750870804016074579366355490833089296184541453484677109934590843805712012952485821119110717,18423931274070276061947964555757305044234778872900631315132780034914914435506313308212460166487619,44645776712785658151171377428048729481587171508926290108832965564327384155192022191241478068039093565040447561319,275037782020220156160551654012731531399004796958274998796750785525144469375805093633859187,27260274100781536395216873480639962732334286711155691810624650016420543114460793413263,2971918885238851062441198376654847860234123622429671653007299772154212182981516945,223316165433602346149616627553804480859835573895810401384920766971926919393084089312911005,252563705030939839641123597313348869937,362234426592839871549864998254004543314,81210194753631472456691774951151359109650363929126144932317798715721636597056110932648326038361841500,44645776712785657784040441570225598756619863417974836657528396560833805913950780662556563974828327609523358506981,365738202831140108566859297343287679959066205036315777050504418679007402947340397307342902231430945524059895094157298,2956018598199500906239544252601821576742002174351223735710391657444880454525219668410043514393870439743435983809074706416345993551871]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 137557591093013433890811736436299055111794988514889934884217973555403533449093813175200758830036395105718182181553395342911449267783688520599293156699159742803216628402428465446483281513463771467955559953288340050752430452825569425848643167108471080742504738626700743306780379553516752253127193248529619786385587111742648168552357020199930024907576029625543097255142141286260634845024871953092760638865810275697201970395152171940270473173538819956398049047308218804380641364237674827557437788515654268127154083375867584035644801155222220496765125641529387006177003709596089684954842131747536332191425481152287711820532049381000822535290844775153103793593330280950763137360219564702512678441609881479192151054555590769763584057699423245202746100882360361451847959265204403134286688630048360385631446110885228810060475200867764536159084635654797341648084830424518108061473760828658596676436617053757161761495529364171506130273722860353587732772983190719894552437070347584352601887960637439174950082976803981686928948660735189568676299830073385941188851426063691300350667083218772070128254420536573796503832397162575782226995969569495770511046932304145231144875373498510458208872836230033576563219585381803359134884951739495453164727017520423497068256559781570869347415653751992489430341342098521089180487302131772346992037660877705209894234426077725410290542020311144312369361581392466229440429938570978059439387272602567715039774941690444329865043972693112786005888962277917564997476676036590432671404517078717468897182312789084863574289941881385645202297681785871805746005329595622177034959509681294030082552415275712831742792763556596542754370315448897388545416608058244954737798968315596472594896461603411419313971564238288852417773139831389456435383770243924817189069658966473908643646580566957450179812643258418238794285808646489755213939507883435839375871700786514528245899082143928783499079307146603830635854106624876110824570528851937116747235332320937017044099602138533071043050711828762223572805469484832529035440753645479149429735231482404157046771760766812861355110629492283468402157665298985754858277377853708733172393711850262462062613922832925938119914163624419581965416308816390888315429206572682727779659589981815736382645386845623978428438872988648163602454492691580633464071650307559189784386915428105820112774412875760404727879133252278507643799862454132863170868309339532036674224589075898408002403009882135991664590176858813067586190824930365743567357056810910406392351514532185908840956287631114627256738665308949674505727778908516526844118123436251111470721291919908185732225810633211788979646297684750896838110137586600187864790665694257162960792911224469609934228839591702542061637498026188264556117637145798227908596966882482879740135940699817592977129680360784114832506415235483029036620701602357393263968306358711286552322570764689803731040214)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1003486854690409917802190833469614188051991332644246006008551021648445189303292893283443631528187441291611,81210194753631472456691774951151359109650363929126143836102351398543279228612800481756906993928479197,365738202831140111574395923900522324478253705711810482396936706087490551044261321825769524924018190998667655395779071]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8414955705295358432568761351623087109180948852499366909602144198827100693586746191103481841870996915247561384154847467327494858318484158704986371834630312311366763099274346027970146633650568173328044051262220870000256670782339639466639904711626705608599660598437483866475540479022839165206202874635330708885565250115225838903757262112191426751711019516324406332202237467998412810309386443584453066261705767640158105133455452589923332430324013243736354465626004397340646797610147164396513101692856621381762279826892431286436163367444607989695250933387509907420517754021574266706335312189034728656061626381735879187887947703498262448758520328749699397864855883582347551134949855343591814799621388921157773243835483874929529575364582096586958844215922153299353891482520328500056432945976736955106069775087603310752053313210169313433074962144529567100494475485634164991861239787119591350683184285558396761840413161443027357918167996144647889267222149460165132254873707968584760926768782355968507514905898409310330168478790848068195521332376979524788073374828451498996288315263770263312663701238694017724024913127475793085075838784661710186998771182477549992356396497690309985520724728725881739789011897056787281151929857355812082129889805005668431640492102209179799977109246512247791080458171920896261112788492451501221357810212767964126086309684874782992107463625634402704329810575273528879563478323099491283102088101167621466963056808074138420333869869171100813545637466177167066192329275692793782245096458634287823742539416239761565511921672179653310515188714976813193067091894850464844382003830486750519031706795730894963543015007654121918937519920242265707724101817998204433098186507423591210968817964669179876306219640155073010977425464995127927972971508524144858455102137362627980753833244299010543068693278506959060693466840046687123006835160012387888653699197810468925989362752245001946513830097873988883013713895173466918528750695213236996520323302051521249431767814596313903581263932960436552549597425803122423940820325266302923829532503477195076358600881068793286693917068868173606823067448599421990781298447299907251189049098741127383261736777172685490745433937548521685353988219138980477963530724663343739396710402121349988627759576964997636555466951014688627455386483381858213211857060889640701016664512503466541500261648699729539727232039103229965050255766795764131646247232802542743397522151777043533162944692763398331932925485691745150919703814773827578676669839415994159589414230082627774565523395971039356295880246258277788726836479395269292095200033355198411282882656459849987890586628571150077107388757689815139025091997940789902046169571520490549758677238485348632390755986463924171717899871517142416085223208)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [319035490661869588767247785635882050165,9913353851761654352623507684466718641314741690567156229992962817204990140211523496308216185332461,223322418399099196941838899184201189221982688058368099955902654978264470036600382665794286,29856826164950110480574959574229743,1655299685651887890159782656728240904864029639753343732,28292005695212057812219640813350432223767793588162993058692158667109518172008473862901,4529389938591578280423510511052432729011388803958165254749508993020460936887861146344430977034439711741186652613535441662,3268310416200443119517873316677,9913353851761654352623507684466718641314741690567156229992962816069036553122629989976381411402598,11419337388782131768570388366828925458493219689,365738202831140108566859297343287679959066205036315777050504418687985772880895252706448603871726097449295704643183470,11107083394542825270490230498518429083747525488,180786690857339584503274565343962735473,5449923915134968011587230567683523447737922743530638457323655716275102279276970116101376619369686407699342332,152305388521519476604077005692847075133702267695112495214507670766364889866897099086339430144611361791]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 8739881372249417587827502193930573735045162620657211298889620744521498402276679499035012574240415386698149134727492627683451705716612169555835032170694995884808663110250010885310138436108951004347962030970874169236977048646029483761938019270630854518056739640459691535239386471088222836695177345091425114689756469090782781268793034226737036807264283836692658735680291626364317669008349122912875808901097052949436904165930309592620921545974096837832067554431470343529068307477700242479335334201799036059472561828441948301760545474941363677943617474373479306970732397564192553399479996080956176496035265254598527323518871097925374653633595823377232185127102952327791558582998498376256342434061499424587461167703279820455482125784914089208398261766617736295576952864588910172772096692953386625353458935161461628488285257247862720245498470736769628899274602431742991355519789899823194174631691323448209231226908331718116819966291235468409645452919845606232000174504002430753611308617790860615397494213475323631743448906527730059496045191886325445308723345327708848081459427547447311524713778249188423235065774753691255331788797983068676009898458994787984497659247228355761771274432961002501621006533772368521284366549489867557597176819821655857714466518287418742596795314489225478274169392130298567557156344993886038818435943955449024911870474820082980125976705788251303161834413757479946516333824842667177566046700924085052840103894091387649011560719913131395100106088154514225902158502808078537293350411089629407102624471062200139855669234948025439527517811084727844953047692221393057517836484167265030813524846342817938044136959763441919042554918670248507250770789632352641459022192807263141809444185372944027891935255140883088511896815104124658074646068375609809934406027020275537607943615959527476891663070822176238584610396616190364525774754377309566187485473848854112872670845273199647880214820112173587425017953184199008892316641091647136872145045508015522493986150604806424128436032825715118239747864253535115071840045411137072982958053367392575973289831051601321536441891848009398553699942924999801460814543278682925346170565471388075422295993032131905423283410219935268404429495491608018543195175080867816985973855405978692065856884652641418517670940705423523141095594602729712633013889474104986718228677602823483036458179316360822059167426480062039578841992256973706934528627850119532893464066813370193262347939424555577300193970007965853214401006614833863208572580467051504263406318583019585917724330755494761921682020232461795728526975192944142895369986518265640481772252027791231077120030013574154911064315171000187685610287821222824728783816595901504168429920603375809678043970888735572156364147527863434626712784112184088592391286098615816086554364594403318288453844282547903540)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5449923915134968011587230567831745463813939181907118486331477134999792417314524289894999405718829058639373329,9913353851761654352623507684466718641314741690567156229992962816068977132000744291723186253440419,218001829652820687655492902081750345130,225278414936996987379046390168716497492288171883329974092387075653311875425726,5449923915134967991215874215115423201904687360470232025541430989460510076254260056827698576028670555762828786,43832742594644376004083,2171628071316913197674092709109559348700844034776630088796225963983186770020722118079474279935]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 7233639720334582424005360253859729645015615058355331799141846071296985475764492337978552889667431110771397299229490737134804942676924929944006248149661209922805219357724197525567331777403804531747758408769492168908466423839376938346875065531918257433735584157098790953848235162214774802445777925349111436978421809951706592600874043113178350563200565313714406686789223654999337675973332841327645118869863381479569186832233837567787900507845952114557050464288237575084733055842632701575873323937686906708933542638000651323384710556041661136454087287219223560466856800311328978383284436269269776741807811863606540285734894538767819373857345532625279735383808010350936367288346942997360626952591209457382744873805520901162591543590045231110427842875796131446447197135826777255316129449803123957949432190766258676907617712420047955622036891084743228191704763827979385315823459873597470883580622603446128298333884793671750138660521656491668332381146777926247150319413150695627705848208214282687717509340948501863963870901548549143127613241062082885610477975050142441680178618352020872772124982431552047639644842612953571049804440130958378136339092900482265805300432255728125297902414847355390879921902979234867352293931769000667937866798939466771984425330842834641024931530531357353844205032704338775850326261116573600951576468212053650807718231217083991617880267314520886190477512199323792114541492999078058077910954203413655467380905036892106340124680893558019398631050699071443709209920617126358142586982908613545874804175252288652043899919448857604893540950136541773198500036456213900811679559037656441994892665109581260307379746275703687833204089151810143569510628100828173813933787263490308142363133878776917857864776664082248203026576651046526716629329010514794058420405903516806112295466154141985339643702461287800377242878631636532690624032997390354663846017916947572400810920806228906572411412655945884547869284384420459401960810949380328772419711252985613019397361035132220637611559829614758992817309403379010593368594361131356587684730222110998028209477699842994436125923407885923461574499605419231445956238076962979855910614361030085443076000565145339441291573842131158590497590506044458280995310181374547662984096243190615513174171213310020220868634576235403106630225909062438954539974895759654207863479002266667530232343793870861455027298536361718148822399060579850621110602975750661888443884493303970481371060406869172720029435791634365496515453425610091840771691482204037687084498253126996002671108046888995477190005197911556987110895086245054388521865965040795421083426017248939451023510491945100944986221240161836307545743633214895521470408004782686256475781298632381381830157434612408497732964410262124005502723906672925508)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2285681695678302495396310000695723015278646812879657189659894658748294204490577052184285193934,2177973983284185192088931761632634967271229,274537969739292205303132005866725817981880953801114634208883340924076598192866766882252613,43242859934308968200162970861479751,204715715834672573900997509266607875912,26936109645076196025629157068285770,346274035255706510375227125340631607115,353595011656118440685056017081438381900,1256606171409575214792891502314458057750258204478618843580860555717749577182917493952833973361831217473360,26611640622318853075550610796062545,9358047797620484226431331547672437147568925003349392515319540261703957042401475625997607195182812963748095828,38332820853848377894456413829764330669874932308350163609320520849240127684909817984376913856175654430975935489878,40891804034951787901651199498921816,4679299420635788317194386453828653646224967322796650831215880604127696545466979351259200427275427386339993433,38332820853848377894456413829764330669874932308350163609320493909014090100460177933532230238077013645541270202202,38332820853848377894456413829764330669874932308350163609320478935198886328180589890483024038418379081324687370075,4679299420635788317194386453828653646224967322796650831215878776269395303068205907196316370337299051571160924,4679299420635788317194386453828653646224967322796650831215883892506380539998545309550073743764316432835389277,571203542558079628563767877664630572048946206396075540919907701721970280761511464921243725038772822320990,4679299420635788317194386453828653646224967322796650831215883892506380539998545309550073743764331828682532703,4679299420635788317194386453828653646224967322796650831215878776269395303732414237084824498976472333050554208,571203542558079628563767877664630572048946206396075540919907077181322668831568103905800338175939825477474,38332820853848377894456413829764330669874932308350163609320493909014090100464830474946010395486813070303562934115,38332820853848377894456413829764330669874932308350163609320478935198886322734742791752223705803279953254424880996,4679299420635788317194386453828653646224967322796650831215880604127696545466898221620784197244224313606907749,4679299420635788317194386453828653646224967322796650831215878776269395303732819914992294621270422958402283366,38332820853848377894456413829764330669874932308350163609320478935198886311842383817993836048045078593522418952039,4679299420635788317194386453828653646224967322796650831215878776269395303068205887384437972295288095139538792,4679299420635788317194386453828653646224967322796650831215880604127696545466735962343954983880832738280974186,4679299420635788317194386453828653646224967322796650831215880604127696545466979351259200427275427388755912555,4679299420635788317194386453828653646224967322796650831215880604127696545466898221620785525445826420397942636,38332820853848377894456413829764330669874932308350163609320493909014090100465494845515356601761137502588615370605,38332820853848377894456413829764330669874932308350163609320493909014090100464830393816371979551929772412867028846,24957435293893302142006753274596012796442294349154119878770476768265806654286400264089920125138628535609574444641726966638447,38332820853848377894456413829764330669874932308350163609320493909014090100465495088943902852095063371728791119728,4679299420635788317194386453828653646224967322796650831215880604127696545466735982155833381796756099285755761,38332820853848377894456413829764330669874932308350163609320490915858736846776318607797365450475640718483855091570,1365925023934465614586856837162196759098012636382007560872080346017174363114359938257772154839164764145817311620443701149283526875400950333417331,38332820853848377894456413829764330669874932308350163609320493909014090100463501165820587063679025965350170765172,8825953877872353256307002573000095178757231024525941839683161761662628434680437398253569020390886363258529653,8825953877872353256307002573000095178757231024525941839683161761662628434680437398253569020390886363258529654,200727544703075223114788996453923891064,4679299420635788317194386453828653646224967322796650831215880604127696545466898241432662595160147677296043897,200727545010089185166370624409654503290,4753999269073820604859635640187,69726994941171829658663071004204255258047389134163019514895588286693166620786982774792335426037327787,3644632099622890358545768163246,5138008103360318265636802573354339377956354521943345792713118907303932123909919773085597686360468534807603120,29857420399139886651724731830871985,360820133009094493633250075275370495198711297378095321186580575218200073798171686886672912466842164780431521479714410353383286707,194748527886597060954438363504550474099199276328885,40242836246231324793729620228188086,367306195531590851422360619663946638371665830133031471286941341300319201961911,8386827364322297214696242204451753649916634734501382170552,4679299420635788317194386453828653646224967344189415328973596014623706248889931860742675970144757380062226365,4679299420635788317194386453828653646224967344189415328973596014623706248889931860742674641979184072974510041,6238887439035552591209997756640521642455317320487649777693785273360348707188315913872516996507824617603311597,4679299420635788317194386453828653646224967344189415328973596014623755252210684820759421987585177667827247087,59841375244942332338625189331960170308482612723730275129371475751662730803787316054392103988608585150154923621542704974940712243788717461310879088295392987620419583]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 7791383715913823431115810770035751221487029833447440843705743432823186753883764435491917869499348381732314473786530131054979253104310991893825894208298971179482648288117691769788666513833916740496548643049536884685575121268344381841704543236631950432023774580909645778905217016719121666570193568838248570966651428805364340791604107323063413059202482471863553082497060822683517085735233337025134570768847140931480267733034233681685128135914149890316295192311960584255996159744407099399607911946113432078437761344263428535007499874344977833847301819618133179625812523748054198679479870979008106001836889562875165090395574582547867022918911869519070024439162666816578481268510735196135671217269457162018754367897657448709127755848543245790462815150889061138100775089977343041982350172693332716971671653121328657448905760987568745495050790497961998787167890716308726083876770350940230016634822436763862740892142559995703150223405796434910053470666631158763675847781570344436486860868962962654058342444702876638742616309630207742905112209966607014135994556376728185510219691968177692957427128714618511859840933394320272150503533022173437834799737087081491337699933840446918763061632770846889915979125048550148707246411786229523818853805683807251386437322824555380077416016240030346879616241016015549541170763679563706206615691789963029314282085233289826566716872050423605911915826460878510465785538257381637230980652913391121126534464895070161518267523258030042845703351980687000588903435308826127831109301903841878892291396164864566184149949778405197074045181071661832499040246412930594748550920650958300169600017665035295161147181412204285197202687770972817572357016349931171378967468737757897992965101395241943683700924493055648674696524703738618095828092491181024921125497666633910563047075006289722957922527342530692053666123575868407047674302986568372290712197208305966483227909088914016351113194902538674799151496627299635732354519801300419709048118989638311849887203898045233251402393310634500313708156450109782894231967696743621276105693692846106163056113596401768803951038412763802481701396449495408983354541378115782093048735027688785006358383666593296786263671580591371879553819842143076525809304825230194679141807097861796750480941460970492147949893854374268889742605895127679304260425136372332656688233337219892378959777064337568699139567093943888387025143481549264780077135582438369071739126784054424765049146185902663503269431770626569571566684605805776131348454144372587161840885112590748728332740029730801135536200376211379558421521576107816342338510305211015070598638839680166046089359624155606779789378890290638796976409107809453907771406524954276025947915861895933986608611037732644634042768597838110417813581422348921334508653221157845805935170680522722608234963136609357752153820491805109975402544902429120285944359613364445525382074225532872469348214112837491564841967967604945986845792000433473593066719868320278202475209004971305292479235541678179925567992826806527198838434979204040977)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [19983776343622016633375197667468509182659307603,272548616040764302954863355782553464435979131707533424125719388615158209211605687194789974,1142339819045469265921793401815483050240322605870621771457506602879873256355748556763525543646796105295974,32373003811553373743090387130624103,993837928415444603526005577837631785334039746735974508,184171330031448275549305191555588928492453888796785,4753998062509238268276360882292,40891863459700450932625502382073973,225985960004826032312846309133898262646,8511596062154764362629769409665920913948807254545345729590910222439026709051395858904210481457276,36348613544294089822331010536089725,289791906470760074139114065559625017471,4679299420636222197725116805451337359313093602925903687768182216160456228116146235120947009284286482764376210,680639842120420665386311013702735052843160,11585384217219849898359434243686901737812812761810303041378786455130939288494056050122635018018518334487915076685810796892369392121260188,360820133009094493633250075275370495198711297378191665632801101641334517095460494129064139511818368987170998475703159158713985183,571203542558079628563767877664630572048946206396075540919907701721970280761541175482186574149973748852897,36429733279186757736288703329314984,74125583746306014296586458856075011195848450563143961476704442,607236781166994497352980530350797462562675880073341880573775423685,27259962846215261509900782778809840889290527955983167650552401611030261028359587145937,1005715116232775262369950350805899297431625486799877448438268836190010503946113785131781389086614146361558,67492398958009507591831460056030094686180034288542475771424781817071026343780720387325915194669296101136177146081,4679299420635788317194386453828653646224967344189415328973596014623749809022366778338692975651342157141354752,34238985495089327422093532638325128,122767958524508699323326182013315846882777284095642951381838372554547477421057547671479716687244274131,4991224191936953688893710036055005813745374362639187222241393411675698048760253040070992027094091393239460308,3327632183375886455922232356840176549064768325119594819418283526126472200818436567,2572472061417274668739681829629373618975665729290277194035638158152884879651677689738811724931130314220499654314861636058,2490030020998205212673540920549284526112486700141867622154034702112312704332774301043354515076021657147510520126650011841688445757951]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 48156801168434291191244411321106621358285693055040103281697061075455748061263674774333802030193555795133011386383889278283789876228131314058670509700163604939197204258593601696407236340596075124243120064638423094769637656704503085453186041198257047097141181338497591832286202887444860208601711185365558890709893431261808720263270373513239102440684640696103067703441780389680656842274053038394226818631391266819194666798010177954550699282034089347925798919695096083332247237687847415799012292167183844903766822905704621732003563180307733680800643996862627585677607532380781975452821900387813028171375026899625025023778786137714475617843028322764234910855255159722773260865273735364016301484380306035398206885530566223671913108008814210639702741243267111899198834298645692282444108233690506798774974814002789528166451084062512233849589185449375201328332574589237985662504586426637049536806726498129727211707715244390698157391438262058514232434787067740283561959885977021096591601596831141339081382616809380050840702257176871299066882240297399165853576869764854347512767425791328565128806306224915913557762753376669622261359378263279845306648280987536238842036419157774681897174940934772017490491888796339643787945762965327966393073323848070462295735564387522637003413851001469575332108694873440939592440009012869055358207198971318240494037357194761189916698857888933041565581585584385063135453388411247462330827659796591974858339569957461682996352105527810495879746627394749407663246839141748580585684692428853430634845710126642548328428322367149261303786590830970926676053412842806055161406441012129314654372112449055214776161887743818566880374923135330044878227620990303007303221951134363564827563685803895941657302039728757273675725005936541417851076237022738886613553128133628283879868793955337204064273043565410767053525271552484409640191159735481352773266385847705089482846708124667314767377511298341883033355411136861709058884615386551173442637766776223446567885345450959858675801328025455881237128670461921748180256640862072845197969392850205922053890674359869976214746790638163204929410067560904587438293479869831280394955612156685989376940760240563905969894064248042675161536414790685259028022945120336077539983568597705786478411798638499099515156364137158334155190992605311600634362070414419095622426213306936245019388167769046599403910925081656006964578053394999588588189580294116256335272139543881439972844806834754932029491467740566824657399272554719940819697976588967804826997764283249281749086676678770247821219099318630463656236758166150037509147909203675656098572118457169330852335890860259085032658548893018953253967984467165457513870866772055978473645513834712509972953847646740705162263265547904206464192641880002450873617319067553588431641117836959351110826813450633231079678722479773830455315881002649393141947484866764)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4446988934242293590981405944530,14986323062073815798311684236619404913496164931164206558617186635701632350525938120916962136664792,38332820853848377894456413829764330669874932308350163609320493909014090100465495656851371754341709119472565070554,44285042363984153605121349940119797513542939350892403893344642612396993243,362783067045758186333154098712749982938735793753612117180237913355979557612252,1069691426925276478632840243933,7339766774710786916783191543551911845821534650355686633900107410473766697577498533327572481733637261817391838,609280296867303917101282963385620826873214643876853908965013844198693609467804326180541109024169033575135,7339766774710786916783191543551911845821655978343814445342117816652288704292991265804359604725863591952100064,4991224191936953688893710036055005813745374362639187222241393411675774286632276079777946092910358353586268897,4991224191936953688893710036055005813745374362639187222241393411675698050089805831715391338060835958846237410,4991224191936953688893710036055005813745374362639187222241393411675698050089805831715391338060851354693380835,3763492480380742175149576858340,5278669425574825219746456316645,334955385490206921682266297265050481673847658731439896367935445634640432593143457744137459940234664759323749968358118,60127369418430766422287905124777261843685324577858320862736624408077945131414834649668579459670570350602918931175,60127369418430766422287905124777261843685324577858320862785676238007066589639007679123538965336867023912186260200,334955385490206921682266297265050481673847658731439896367935445634640432593143457744137459934188707423619702969182953,60127369418430766422287897664260878798305518027432455020966345122028416650446299217973799817937772674857083972330,60127369418430766422287905124777261842780699002019776213850463941722164324163698454362624040006348364480803613419,40888108580347524619417272615362607626202106778740221724601494828447318426335689373412485841394368183665722239724,40888108580347524619417272615362607626202106778740221724601494828447318431780207244147501256808361902573745187565,60127369418430766422287897664260878798305518027432455020966345122028416650446299217973799817937772674857083972334,60127369418430766422287905125627261007092658421314348429285737822327965979043916392269594093314097185534098123503,4991224191936953688893710036055005813745374362639187222241393411675698048760253069786389411253593234424834800,4991224191936953688893710036055005813745374362639187222241393411675698048760253069786388673221676507517266673,334955385490206921682266297265050481673847658731439896367935445634640432593143457744137459934189740513349823862254322,74559475514347272773097493259040251547507041084008103280436781746948800087067921125383485938587469971617078160115,285804709201811064169026026941120457460,26611551471291587848570910898629365,83085918227590413255164918664884562678,551688214137298088192765067512814272462932095283264143255310264970463490282625034892801173599287754653221450003098359,67344752700066057096963970862687423162571636998004587876344782626925275365904692429942733861683045530891314113272,8511587902074554745493101832850576142668810454091418204739101682832756467834412405818910221708025,41657524977319447509379147341180510025884494834426,44045426392711730179840097079512999902186437668224526512033761623315438696065879746902865339700420142514209586564693135305468,1664287923620950975713233509933789797460869917592791805,1508504949279436735143652412533145403474022794775969872624916283564980043380197387859473146657537993503651653412911271767500833008382,189559041062667208605579472592704436368286839353173057144068042545325668908074867363826158277719666784512405182438560714425740032,166738894523250197093122172505150971569581620652100532333017620363424604872358390900606952495015229998268714797417443987949649265786152397569,69726994941178792305626765932378901498119654056987451741894428268992294207514178701045728244572203780,5120215518397971807012783368965,3712319155135421304552066076051594619830625924850740239590440760472815602198128646948932209618382626221673680163362155270,539746387423667312336533672536162762918607707192265370283100187399,546330414350060317990332125799216692402529003939438540164006259464,40641904107119963476604881577208444740759145829783553964014995625125980937,60127369418430766422287905124777261843685324577858320862736621414922591877725658168522042056722946095253070916367,27259962846215261509897491568901514703415409254830697664208494450653779779384809794475,8238818232178894949334633577343941454829921991042390917592962741305729121582726507827873626985400503202065348,8238818232178894949334632423802760921913310387298861872006339018779548941190598942052425820425229792738126802,13911880448688860805063800530899666663330989430623062718995129585672196704463889145514153922282668279888465468363956835107291674153879633509075758079]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 13984924190281391905911086380242836562157206399684688415012015184411507330959259829273745094842441072310130298935562336797971814386868853334607354754428604931826485979842456853508006080855173387981714814677494815600197408935489768272210618110485063230530600541135014971047226820473607266668935455763388885703154838138517022278732090974664005794532263314249672554099858054791040878284790464636165325706612742967344434719126289778622011093861374918179547704805257763446224376875908828411438499669783482492229788158563694840198583131434551054379323496193192934599280593059811249596785247874383847228894489792609724728658001242568333103424179249504973941375847634082394720548633785339623505196272023883319407921040839621740810865648821243276924682299153974927507397377124440915501546988816364419859783362218882305450838320076453996682254087361689626797507756365306450383336976818830237649161261128727363690694442482352574437423256424739201896182453600292149862514645276573270591925364071118819096853213465435651356540402325186649922598402315057151475840774013609290360053710787531772202262120371426664517321263840894178485794916371001584838812343897395660962565863245602884476939575726390046585721906242568917721217988125439775463976820924769617577722003340091773692158787161373741652514887348688913440604860552693969115866711064191974553686184302139956012412078991053494607314588299056256350311374704812573948176619732738958590545752481955134014326089624114808827409725155775718419042192684639887931583642140894415085398201663702070620903547234262354508421010299188733110886689847575487637337232324215528037246052449380196392077346675358226357737499906514868835658608638026256024895911756949194988498727295007842947619075542180091028624215350920217133729095706731052892391818570359729763925491087315069711334000011067308067077102690467891993535613840523412299079559075881712547433312119866606973616433721988466142091399992248910083060688136520290084404481617309883502915864950094452244496112079255038159761274978629756450255827321768340497358640478592489824742775761864031370926407539290187252623825059907320262404792708307863480784707697580190504771310315721143817666487400506680416512731916938924768978036580466907565619098839275907547787932048543173801217180102346980727336748781362683152969983513230223290884028987961460337285723415208565221733383166376902551636418322524709532285882383688304459613707989411946022322098211510824781273510098770614422090699850593926629610123545094885662185739678050204955343696794906044813271909424032932464382464822590830263762054801090683117015987872624021802589001421751592551177646001704265518877545305000828822307104447213284047931214392245930673700679474965351651661973487133750558014204660923504602114589430561712676879644072347514692704212453529392318527890797598186963107784967501546615177231018846581211740354341198134451503692772705769432430001365894084586596097717894595884460260785244183117776842733155164650903283982883884612)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [40891873363220765341768491141442588,40891873363220617461566728757324831,1486422505625510940827396693403717146357160,4679299420635788317194386453828653646224967322796650831215880604127696545466979450299239716106165663729561006,40888108580347524619417272615362607626202106778740221724601494828447318426335689373422389361708651217068553776561,5568567401268523104676451142975339235287700301300460706772753733845299433775849614690833107996997188233686209814916607415,1256648002579686689895945126419551682258870583844156321757421895529362752750244178649697642757112025591225,26936109630568790988305232090541498,1077386947982464997107788400024425681000638552798576884726948457234204247737945675498700238324280160529851,42269215117471162128214846781697468,1238726763766177085175893630799241000262736028248887100615391982537861203165201902152465065274589339626941,121319355060043456867103959883122723962839407635902,3307948675236133855555488001471,573444380992459049732363886901954687610218520873771534798055557155500022774236804331966779869250776575424,70000534789118536344282701038057121460515948157006339998708759883656548217489084826277691693729951169,573444380992459049732363886903764380716317781023347227263191491445336323155611657049822835020924742380994,69726994941171829658663076432952411077273581701253863658347308769303752115602314462141591719354936771,60127387775379220858506110803679191815745496747889904034157311023385481664086333001446030898935681928658138803652,8511596062154764362629769630643148457433192941568508205634737570618609757124573822127556456984005,7339766774710786916783191543551913656066955705240543425335891153778197818639138951556179994957277559674482118,70000534789118536344282701037836238605953451063920190849016023771645985558356058856504950771517861319,573444380992459049732363886901050061913051988097024886477675182875396351019036487425408517494188955250120,70000534789118536344282701037173657478333727922327762994884855000952692783438226342556687757576613321,70000534789118536344282701037173657473396410781342015373282176472234470687188757644159056771113135563,1110983119115132067228796997940546052722898731390363675249389163009153668062326263103923597052494938746316,63734749182519828696564724355789474019225432479602448114241675454184370644205007502748381657230552499895983517133,9101173711791161894740791744861200448247195721117855242978214148892780793859122411306348265694104625870908878,1110983119115132067228796997927880078160850422233728862549040590806881293540336705706917976327639361760719,1110983119115132067229100554792627007815703793324414265499030429047525854529711026894397540662174745210320,9101552229746282088235805973712407933170905968967980260995205413081567233229119359552711377772976671952055761,69726994941178792305626765932378874526654455005099214779794556971460167035490605101038188097521692114,74560025954015110390260279856055020288709219932905174375566662148228489346910998040726598967754672414222182362579,69726994941178792305626765931937162770332886266630626657538642437847399091168115555309265727290191316,8511596062154764362629769409773782094988992759217407657517067115974712808728101006635106375413205,63734730825571374727601839383897689049893882135061403500878408893900750778312997312920106309648168764268618034646,8511596062154764362629769409773787032306133744965029260195595834196809058196799404266092838890967,8511596062154764362629770072354914652029275337392883391364366527489583976029313352529106780138968,70000534789118536344282701037725810666050306600642440797374560546964118319784068537255930247285681625,573444380992459049732363886901049840962804138338887555119874415807711815807447109787184115792700640439770,573444380992459049732363886901050061913051988097024886477675182875396351019036487425408517494188955250139,19535299221070966480474747032043497680779903086264937890524436166287522059628839738554046494998384203250641458533158267216482621037063644,573444380992459049732363886903763718027322397840129918010679155633394170214910164572238971230011649011165,7780120749819315026433636840751575428900493049436890187472984887068228592671171817902929368220763651980766686,573444380992459049732363886898335963884784513342271978895398196580774692533829601838751782610424282852831,2204283806928639896099577015865492395954233526519419499281201569894303366289418973073232014816,38332820853848377894456413829764330669874932308350163609320478935198886328180589890483024037090051356439976455649,42090562382727727232096686680918748184218456243759888733905870088633811959070062781117225921760990093899005537763,34401264526974473646414918148337125,8511596062154764362629769409692902254987540839833406612256008223953801375460479289191795544665580,10981351445783355112192004016210970838431227936208880497054586521034926664191993644579654699757038,405148175357371797837620355665511894688446493162464097313147182689025988529748170559474007340909167470059649566354943]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1968159480287901749959092226440137500269204271490825251114765804083866003017141306994953130845117511100960252693446508027297391286483295803139220702031272595876955702293822540478687749007213651969988728464462942555251287682413111200621756049378695319093267063521842264408628920135670799573966860574676183679721758147320268653635314960486764993256397812996907579468982229706121501592950557985032389415853119916970397510809279029688187539352625215956392539447449111009770292786046278011039630690020834161962261634953563180435526167295160351025223463975228526476524817474829840957804421985691920939461746855413514543259206396224097063961698316339519346549571711603379627412337585876314975957781671656313286376073808546785338589683000582135413333913174217866055001661657366260373877714474618475781006511641540364115456602967062168780086581138112724467392350062625816196724889285016297779676653036138798061886502534007566849481887941196094499661245976216188316044280245947422699988991698373860638988301847329740975320711582998239226826244552056486265050086036263129085043812086993005151894869344367446599925022636887358247957321595654106692062416962929651703967010492195910614843734783367583593718426835440698766808499856430739678125566085005956057889885541918988228049271016140196228783447665570386224189084660429792111144842925270370221708250927642384269652039455308245861866974859051378540483271799541345851914964621723429454593884449545080741170294820359685912169764064439052140716667830171954887783716075633361982703294531782043071502636837043459692977828232498522519520911781482550724272268127943102357924548663125620485028113569852535972409297203780474427146409750206506343581027505426708955532032948135563657155067205321418099557531010915539798536672863957567148361962805483594038383349886984168096236278124045934615089596092425644028642939770064363454317272936092069193319092757691091426204642973478334194537959955886969409256047880756499130768170293938510444572111952958816094914545938231138019340127581933762676804600613381481039249803359476874611492153999222420227948922912296462564008681029836422684271297749466172957423116738682519366934377483977281127937582669888297624937620779832270446773253134351869148476590530843441822907979410737792571678482329644326205850243651316874402656333199975053266266173755484892315928261759616193275087097265814398537322449794360870712817615662753587514263726998148817107701978607361844618664234151275464552430804866027820499746782291103579827590075201149482493762815704714235266975727656298016390184471918970976981140548630354817361559023095353379784884860862807325265240049935693853438879863935277831213298337318253152988373614507294621111057599459026900649481098399789686988528660318784828830611771869001473003428778832913514887269390186142461543497484974927475933354582590307559137780996110297733202149820484584289507320321053393442921516238305336501666623591944241229907107902470613068199875495191577837089392775863962594100)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [69726994941178792305626765931716293399034731863506786925663388200766874260572772587089925083580444166,13462207169725226381918853267535079741531158491879471590944,4697656368542844482655356885145592838578346276897866246479880147523828454971591860032501231864172453536640652,1340496505093030931862917301947203942702159906218930983272275832517098044801098672758822383368,40242836255903469112285819234070281,43567457720965612307584063237173003,5138008103360318265636802573354339377956354521943345792713118907303932123909919773085598867402449214955958028,27098388713229707026021020586585870,402582038136814802204471057,55468172858978782463526867483813038244317864449381521253845624977116324111396550131799648836370879820390450966292,4679299420635788317194386453828660883782724837278911589684279864987060989187992965342029140912034405842792215,239227959201308596494808625183474132301737219410008919421279282151094289887384068434702108,7339766774710786916783191543551911846152993722883095808427554898131521032801435210369592083391393010653704112,1039013191181001509110079273640859486566016505814469457472854768968905172741951014424675463140,38944762041267400769707977877270501,74556815046993198241716565973902954077468781543876640144532740132460936837917350530036671184439787033545360388072,60127369418430766422287904627454025433898903453607051476118764628944777114219274957593049365594145166740871557097,8511596062154764362629769409773782093181064850800750638797294484778436795489836771449242321530858,80118163883001634858083156504131693331485508075683404080398325499682983660011261552179236789433431922975831076843,12359480894966119806932607741258271276365461969278984925165,571203542558079628563767877664630572048946206396075540919907300308562024446994681004452748843200796536814,38332820853852205816986905986985764594607510843841588300047938670495600774975698371383189818492754796300004863998,571203542558136669551755538950965819245588429279022945682359636927659326014102772119549843045761207611391]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 226875684088804901984383052732810767672434180936599104982102098692633455692609675885779125800712364111953315742822801731743766936690794700684190250831450369967413963915923225986429848282166870738299997934822695592228350310888378092740819319607602246123546524272598549327476750727371236465453075125536755274523751628629994449575557576836375955798789152820514543734573191142978712661293060043415599762348754020603152266078603514201249419214173305365901980366679107348082638311298071722038403488987805244816969091388405130795326014981760877852308188309753395416430008716671074154997831171412790818415243901631597816820901735756709536581528517396070714730709028613124623963746413691541825653159817820541330958262560595747391237459939518406330532402033033719740925913484931271961599389405777062946076163579027545683846764798550496229728524789456159051487801878002976133420898705991627906718626199610810990903374334898099813201674748534120367227864904171446776617301587559341477888105027261609340000273528201814701308622359913060276683049739529889549102803168518809963894836432566049209366679935792020141834572696044411089715750304518956048449593016540436436625260219282462809595532548693176929508483715804489028029086397344558018341049916563163070736440068079363147912064422323794753279333964014676389213731869751663707114961847509703590031601245362319429302148144668855455865679522173536409027143435184468115942993970204474264396836047783579392657826602555917798370415416278062774971733491255236739040355054079822464767467855331519714555002702177328689183207774385222913755079760287859282002503862125339537016783126001935591491107118609187620127480393886044627224835609579803363902146952496082454092653642729264123863771533067008488787832469843287909630269788030011400757495156384740531062635349062672220254460101234284131894839867432376327950722417533170735412557930267743771229948171368945419812959253639707992768423751557958757982562653308395281323145488121190497384352134509575939018679469658500682251575603868381214872957056004341522658860350256949487704998659699740395216189642806547872299780833278644819427912018859406038703479395484158310191606030559449442345298156325644783913109178223895975782948414823185870699884051821751759804594750021840628164218007188584978322354256927560322363444596799496712397876108805163126160838184055397051814863094527273356314648721370425777236137893847818791066629874795707917389102687181584435231380589570231920646184497092105718450362082975398811743902868291330801833085977735257650811774547067401970614843732235331367545767185036677422839714136006034562296064260858010623399213577198833082730823498401293315540690362156456128890878751263746878602584328482824022347260487702571272187937072760279394638223402410790958161912406000490390128215326408277166387701408230843983732547283840061696534961791183730010898673870450423075549217196)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1110983119115132067228796997941450678420068555979693988111348984998603500689117846743314623478679874941017,69726994941178792305626765931716185546081415405447408652683445416534140220226154880412043989500407929,4952056379684330959547406397562,4679299420635788317194386453828653646224967322796650831215880604127756439817559421416310958396945608839639163,4679299420635788317194386453828653646224967322796650831215880604127756439817559421413893106757716350490226812,4714342874379803979978128142461,4679299420635788317194386453828653646224967322796650831215880604127756439817559421416314352922134138461466750,4679299420635788317194386453828653646224967322796650831215880604127712881680426999348976615876344740139085951,4679299420635788317194386453828653646224967322796650831215880604127756437823392879472299927826096006470152320,79967857157704109531498229745937175761733464392553271608673058882986847023538586821846361193716190948585828888706,9853441257835905293508650334095430128234092139673331783117601561083401998344150818997490964857011172748144771,9633265390700858428394011528146429781917621900713176795238793032502257402239656277422769183758439106838900868,9780049302124223005137104065445763346128602060019946787157998718223020466309319305139250371157487150778396805,9486481479277493851650918990847096217706641741406406803319587346781494338169993249706287996359391062899404934,9559873434989176140022465259496762999812131821059791799279190189641875870204824763564528590058915084869152903,553987629562411690561992130911689511264428752878145653098115848852118778683163112089235162909368234120,3349261682165680749125274698248852585303032754761558226471188179109904520606615044955827324547518661046673290765210333321,4679299420635788317194386453828653646224967322796650831215878776715475557870564506367166582518453637906280586,38332820853848377894456413829764330669874932308350163609320487923069740256997972881026343007244975048403867250827,5406899704712899585503792153323399541274669119181656734529480581488309836096130833223228249582313935460361914484319694988,184143670566337492082965382389299976010012548190426009841908726021115727951684251447689549534390111122455395350187085226385191053,21073691127130314086315473548323828686648653654345950773539939562257595817020328079278714906903149949672169016795426090758286,80118163883001634858083156504131693331485508075683404080398325499682983660005944315677543466482054229053250056335,655096685835912065282033498078717343840120540303796401018249698369430808846106845898223463897442693732598344736419984,9780049302124223005137104065445763346128602060019946787157998718223020466309319305139251404319279264024342673,4679299420635788317194386453828653646224967322796650831215883892506434989166640646769087483801956704030142610,571203542558079628563767877664630572048946206396075540919907077224882801266485695083855398873686131978387,9706657346412540716765557796796096564023111980366561791198395875362638934274487791281010810619755242054594708,571203542558079628563767877664630572048946206396075540919907701721975597998211228649447727894153824153749,4679299420635788317194386453828653646224967322796650831215880604127756439152945423493627220087500937332109462,4679299420635788317194386453828653646224967322796650831215880604127750994635074688478211806093782032261951639,172635677713451532995096359307868804601025770736402028736839252308692643537028102620524372117457555917634360499216118775132827800,2572472061417274668739681829629373618975665729290277194035637153595897926882364223926623458888774860889411533879526928537,2572472061417274668739681829629373618975665729290277194035637756442929661422202010348485033290554045206728550173984796826,571203542558079628563767877664630572048946206396075540919907077235775824854242005425351909678086692647067,5376638963954068625468761850526489245872367879421939271488496291785990319725197507597066322676742232182224228182657183900,171946057904670307105176843560830316286002289039872176075481327964946743563232693693784223158868611078214265232054986937052437940069409599645,4679299420635788317194386453828653646224967322796650831215880604127750994635074688478213872165162478181920926,38332820853848377894456413829764330669874932308350163609320493909014536153496379271540185434993838970486231511199,4679299420635788317194386453828653646224967322796650831215880604127750995299688686398477692763997442198843552,1552867664385369772896907039479434742729005787981193684124205404329081948805721314899895830990714131924234258375157425219167278182561,1191613929833533011846217956333416339184842473157544011006847901323468602988938299654625012093385000988834,9633265390700858428394011528146429781917621900713176795238793032502257402239656277422769183884548693840474275,4679299420635788317194386453828653646224967322796650831215880604127750993305521896836233003259551719174025381,1414231471828594958295829375450061247291603120338171757980808893448600987364997076424408873396541977674250065441099591233941155197094,5376638963954068625468761850526489245872367879421939271488496291908622887703354401397504559663694379477941596332186775719,91052823015155026116368034973180655253739626368145599800018319118081686862822525842364078504263397544,42269304273333688019813505215672490,4337688096481496281369752861001027965470334500107768359129295833701492928162113845814087527473802121626080638392326009227,949721497678330164068661153726952090109125417747454171414117361889743887173749751399880053217300796518830,109644454175810627473534303903680436859241566530737905509637369272566287356026895252814160132470583796,178646102698195527136666871091634346137120027673732678572199577062862903050685263044630156038380009911992694688008028226331134596697601192447]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 3096982819360918979062432718733627568113108226234193721291727307302481476961637759447384006835593988946438255799670147379811353021227479433664319279657571279694400628516905484473954444874144706498211158584684756853534517346138988379368408517009553940474797408506019815700695778725737998596175108859712808058782054040733912418781890122308947518571286584545947907471699979139829896886404281841964164348767269607120056725971420229539440593271227324118605585642156566853007357968486006275568272054592035771431437491496156088987786447587482047619984081879630139809724991657892984783727765363288409967377753592833172159337761925125250867307269145352870120496318503704837034450323035174045171527798481067306786833129818993701564779959768670641416535474868040030488707178260941985401900849027643346864336771723474705461002795034874949699604090106009831231303605370829966254149339069303378970599460309896473199197530968289857608107669585112759837185951875142415784164584001206396287723970622995735497484735574200243019328107302822284064241174049728914851648986344220538323909789712673778583341213481673475458886143483690686600055304317420845242192597148448638399754456232742994706755237694851219854736620847619702556365139913625783571530892459938728080650721584693685850084956679216698972507894986463863189806636738966920200178131999602119274595770520246981903318580229762526972866779156354522039380398308251257178369223629452158371935529594159757191958211086441050256052999303465280489944979273059299941537575392362929782135969068174186953355194961221190079707851190911515037198607928394821773080668771741217834312866601517711068941762858401128971481302499568421871913464048145893064700878245166182715252100040118539444282601735931965374715018510424262745039342654010676459263675229547081629378991743321265956057543523902168411546264702925982406129223658638652355127400131639070492039246213631433926655824865985077883547507517106787873380890588270121424764236311473856871022454480178938048065564025597169814220189151525024370350549450385506747280543090360509989262485361254626367878843702934916369395933567307023998116339809266005957978155086125810072853798765034802141720966543525679813468027005849506732102906064177427823799918397047581351366089645387564476157971881807096807271839433959204239955128468443563653520983772530191288000023153072687986525315470604368733832128708174043964220614040639487731929512160355746710747193955730811415894713589347162538380759651424098401414694900152945176601512818607306283984644598999327669085314244116632597824745178719949083295023232129619358858626305137511561150545680841694699040885730593597301485028323266248629873997907852604305831520921548391527998309660161015407643469625833702261877037779759550857563936485536155421783206753279544107007929965524056250352354317865301183975599327489212468373519317945567893501448146065442867749851779215587852809289439890135872910674705311288310749392230697936986754422804439157990329722936813146566854051128)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [8141538270703694170221103742613520822629327571922811925043,38944762048520955687408947065434676,410065459802083897680673217455949245489780911715589404551946248716870164252744207383413734792592255516105120017396278,4679299420635788317194386453828653646224967322796650831215878776715475557205950508444482844209008969619976760,1529960702877365596240735352364027015705146,8511596062155614295120454825648961595958936376295485538515458912090281652065127486649860930777659,2572472061417274668739681829629373618975665729290277194035638961621921976019931078962740890028814644763025983789791818304,23594858167529844208449983543747379276386775618,42593822826992114746585663704052651,1807651720077649358974041761555749376537516,38332820853848377894456413829764330669874932483599690374951698551797535417167547116196773712881812467412050752430,4679299420635788317201846970233942867851325805332172629975536853394088480858496997885101020491552985383547823,571203542558079628564678585233635272526685017187037939823124435613494094347147503513111781235064842597296,4679299420635788317201846970233942867851325805332172679027366782515546705031526452844606686788226294650876849,38332820853848377894517530380156459973438060997281159189243022079214086004345807858313516422080433297806409708466,38332820853848377894456413829764330669874932483599690374951698551797535417167547116196767666924476763365051577267,314022468434725911711386942093429396847615445470004540287553363446130205120041014609861798168719143610928352932770740,4679299420635788317194386453850897488044775379466330859696250803865607512323065303105459287693877239548588981,69726994941171829658663071003983224127068629029235472216808736542220506800549036942430854291898086326,38332820853848377894517530380156459973438060997281159189193955279488711935854049329638993924880878323853099643831,571203542558079628564678585233635272648013005314849381833530614135500809839879980300234773461394977305528,571203542558079628564678585235445517947739902043829375606867740044615155987565732120625004875362699686841,21073691127130314086315473548323828686648653750690396994066370926031730216924917691249129037092264425510247281379284617376698,4679299420635788317194386453828653646224967344189415328973596014623717140585589596413677512314601285798179771,4679299420635788317194386453828653646224967344189415328973596014623722585103460331429092926308320193821127612,571203542558079628563767877664630572048946209007496988400097169753871721262889355030966493202464903377853,4679299420635788317201847820233106275185169261359739179088951103414936109940239598899734664018387916562740159,571203542558079628563767877664630572048946209007496988400097169753871721262889355030966493217860750521280,571203542558079628563767877664630572048946209007496988400097169753870391710127426029039685959740481975233,453161404079390359319103417565481323089086876542836236371780325847382714233921300651257076949148279485290336508556226,4679299420635788317201846970233942867851325805332172752575180853683635648391373153447878814963071277022163907,571203542558079628563767877664630572048946209007496988400097169753870391710097710631655526457899296601028,38332820853848377894456413829764330669874932483599690374951698551797535417167547116196767667957566493485944648645,4679299420635788317194386453828653646224967344189415328973596014623717140585589606317197826597634688629715910,4679299420635788317201846970233942867851325805332172629972543698040834791682015851347698072867297635535532999,4679299420635788317201349646997533081430201554062786012115757720226071285298804922355006944066369123336172488,6770979117945249181903707050809425279803508794233773374261762351040026441801795171995624913395587121040962505,2040909653822208547015715410588224439157914757208512654428981508353955733867054859546213562322218798161597988211038914657329050923982,571203542558079628564557168427871164459752550817935014709451739907483993168958505101983376052996362318817,2249015048104281745842926040811020507897894987052841823222248415695002863607398690605608907772,571203542558079628564557168427871164581080538945672947819729702752330168893570099220147539459959576179709,314022468434725911711820859279369009440777563393809214618988686621494833847182266551955129016814764473913844051325951]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 6172786140158262435983410578517447185118323723497259798202606862209394295851836728033629399055766098927840462445169874613035556178729881363940566712441960425214897928528637896512438309014647657724248115534826299477696543201953655722340570448983480770378387622764670416396153394034567640590320549894453046508740168963258581020620841143374179715942663080783617389006834006745660648872282566587555060230448613290174872132194976406702708668014667688512165362385061697387696122894924852310518551803820213030353432663503466124803895061320778719698500555395412224843844942045326207399872738657542190031812184133283415394562547051385831810325907921708059159328250053270607370917163310543382969777047264470955553087599800477962044031902862741950488874199592130588919245621738227951308868953033209767648290710819838094356915637373665107892734711240705731035133318299803173138708187269393356302958338575633293332081578532253883711306619206303466607719544065082232291837226457713530054565874362706284254420846505622378154200556594147628494087180603619069580307279307337788792397027214433921744446772161982734428621215348178399456711441170295403606785842695020320334718160423599478385325967344739686854154885915333348071245161399404628777191659689579791828297508035250072475366389376092979304722036692030336839592436277451193625208895875859679090541123930883566539923410722276653698397399469873712438691377661256425570107377452590732331413104086358601223730695292456936317550189519416145613565386112119737135315181624372874270931830468622461522498748510480315936821678405343791294618722630712844464188468583381815183960309610560074453106614814764080177979436095536257661944892412205294455325846963575424841789176205236869039092610176719928091879491591933740658061575285150224285115376014237499935262084722266237503805785545232129505814407879372519356265287829134134521127110468291957894538160088880791527043755028557169404965134972459434363331119100780741947240568108531786996402516389874784364536132530958104648345171244340811769214635609995750940621866404093235989302421796542786673349384203178222715611107949839242524528144761278312732673654701137256920853651720053935931459937161863858505445161168733205000368238813428736512119909755725460448886472008536064081332798270299746297716223000325479266710367280000022215996623281995405819222050438636753995808988840386040480004150075630072369529413275344536029251014012459718315518164984826268266736478783548669508152565722071984070898036333153771864501279868256763337150964296247066821175651194615623237434234728234814077582213302183904030562169909923765781269437812796483382180194399691548084225581471653005826812036703649980010529744865737425699644931933665918911204536609132628155915394198812672741203509405535702543138420715359591992687913847974296043221858104240523085244502173304187117284824136295158260996964991594978696429115050386041952163433907080559224644526063104629127780378776011079728195653145319954245765455464163113534848765516)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [74556833403941652210716120080106595804105963959431015422654650291407595146627661075760242625007706941916027401236,9248497402791083466882058646855960519098655934254560334475129871816762812087364274302858079311329634054943859,8511596062154764362641530758557784027751573187374945249388140090459453905293294312174568192717953,571203542558079628563767877664630572048946206396075540919907300308564018288988388604063962094929363186819,38332820853848377894456413829764330669874932483599690374951698551797535417167546872768244387804761325233042994472,7780118508980880667383824597310441969673270790168164462150670480709727767646356435628132421454380524070090043,16588313339014498360107950516246568999448193322936811659427959414381988555726035592498036581971358,16588313339014498360107950516246568999448193322936446284018626688652437634517856521743122598835711]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 22129312224332368230350720667332520662665573863408171409343322909929621389449033495018793089659585027089404191975866201193970679177274443022545533602974883388523538238595701842601830876034183582869203013855170404026819878475642399148562883713125002484266489520496249466722575456827357051833588893645170376812921475449264619659407775287069741960188301553156831171601732151221393295972625667493983773032195091340848530488752972733983528874223859942440733478631757460756909761939360351275848134173912282245096907598210562724055171703098491527556103293050875198490614566612604220141465232690514632216931014594922402021200535160128874535911938049970019154751473814802722497276457912740885048548133170201237586053154366034048554729962557764355417184381175677212290106558525754090632762125208350345760313716621076777926907641426885525966441417266767199278250450168813546961259329453602873880438267964039051597827408081017850473611053751074265768164088815464252333974485122251590936828350961135036909934928052996515153505469362148309610892594501052372799113612145153119240193233415911779320204187595169084739624722490361679070079889935555340676044819532253122535899314581959247009259359303604685122053388551493609302695832088466255017857250314973209693583491186323403881283608578583080444981079107625469593868124855653879599857791235997865766956474730832857451661571970167967386206022224895793686374097541907085169202656416251897499809568867302870480240393863106717429580451579095986236763393622301658946175063253998794135431889961396448163172963872401923127352140605881230981179435191242697566639176874320028098731839872475494172884457778851769599194636169114750520207065145206275793831812995730345703599426440721275202931176483135373356557219156069385825075836690746993508682206913159817113719008277190542185807840247901982505182179945103224045550150366797553038455532588890066143097482232715073331585022605420793679695285187490201542297836610595951395876851139419795802926421307550552836844431491932544721021617871027472846517512966900377211937845568827321792270891084685223657471708293642292629238905749220483079534455532227927092666152633981862197498599085495113943054064238845958243209487521180612588355298734156768040595155882167610405204803919269079606766712260889236605470694034917584976495335155201123788971811549026672050635174692025844126404652925905250606003367244522446148534989889533618508656726116002321229528462562746359097571421246848219380379122517828915839292644732181383243836861299767900581955139380780501959863514792799216372434051457543677843539437819151067448624811911731614915959724242138930572959811617409454129861648250126171056256885884850706797316731999377214346616346984988302778868562342400260410876330894459201902503557101829202449060720653564147076101337451773014678707039269030573373542370640)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [571203542558079628563767877664630572048946206396075540919907300308563353674990465920325652650258392528387,4090933635628274816154412240977589198594431666254538249746332026429596911967581700,69726994941178792305626779502316471732389351307818800954390920562732583758017834399386815962745517582,225986366514669102944205200688178574863,1508732997163863097923444534693267451703691783807186451,8511596062155614295120454825648948431119008784517653160991017407115660488917100921119557724255791,993840120935509542262750361063309478922276371788772912,627198254804726350785742501630168381098187807854412328212050647864244209607802562081648214092866761373235,44048069168996886542009972664585646829571188763762606347641662565239288014024194381247515423118300119142288469656518971733556,4697656369090224592450999868856516990135995257025410054587098916015064095115427346093924527323662345364944437,69726994941178792609183630678645867367626696028096188635834969485086424351197985482303999457615787574,4679299420636255592893909422239480455114711330934168800495532142493544679220100725010179713689324499616511545,4697656369090224592446523656171977732370633768745311965318358800754559231403548389610103068744234986455021114,8511596062154764362629770293237769214526368423542033084100478538052243109055283125270028992230973,8807608129782867063635284602009955591900069583558356023815737625653984680241504883960246334301673215058097726,126832543344419256576531912755434772193358721216044377973068451802012743522683403227280960,18157804745978033617326220297427565619267268079520333389694143367929430393559046418980146830030407,8807608129782867063635284602047029868061874294535468971431558004076375652743601138372417144680518850871146056,70000534789118536344282701038057094485758936521453561457161179239963549454198778393506100423564572233,38332820853848377894456413829764330669874932483599690374951698551797535417167547116196770086104479737508232541772,573252127403118187511214459524222303278976624506184830140863430518298392370302976376171749141328111127164985386674964188464485950301018235355950492699178579,4337688096481496281372760397627571274335614792519136441068456203552510274190407968250820802149654868795891113666864592476,7780118508433500606483511219146156535656783339950109699911052943459918723646244190936361347580509978279458398,315254382392009685904249556491754392233026058776507612056829018521874874077526039876829132994337265887985668605458130,8511596062154764362629769409760302119847489530898301607903293095573023630738346005708298420074473,26936109645076196025618161952798698,285804709201814690946484870828644579307,69726994941171829658663071003983224127068629029235472216808736542220506800549036942340762507067635693,8511596062155614295120454825648948429311080876095880618920753202050789883138616206433301574039534,8511596062154764362656909395409615084956266208821411612149902510297859292704784772550619155249135,2572472061417274668739681829629373618975665729290277194035637756442929661422202010348485033280639643822199213363837384688,1414231471828594958295829375450061247291603113872605419412188259286611768173103689859010703058603331767683213454516715485548322600946,8511596062154764362629769409665920913948807215632133795617634909160135443512428974023859190740979,8511596062154764362629769409665920913948807215632133795617626267393271156968175415947507162789877,4679299420635788317203836263179579299107225189786592276837418826349894000908919409176846928252392667206498298,6590634855755075533105152626236261286011892318736380799507557135363397949564154664601006121350914041776807945559387869069126499276985476330033917795529190914047]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 58878216576986027185694077255220339478317759850505649241993338198112602809442925314284574580420688404658728257670487294118177591649291099248998370077227851227339373495121618496764205923488347831158429139972524591010339497659998958618567087416662330755319507904018850660132557023358661115178660496668641616123782233866605468044967308183889930219896236384085899266519758656899921169413314232492907400024654269394735329505271485049340216800280802645202131322654854001983505136966977950608289292492773591681088231683568240542612917109735489869810028183340269091091450658109752290382372513525023364195425737209852733864747781780581246652997389187728075802467845167936174744979153442225145253903899550831915752501077733797325745545997931300935905484683461678715311655351577196504432064857111275160968715183265090711259976719428647950132842767216037644901838880328508981550998155616110744283734946814787502329658598429359218689706386256514164336489199396074162040902187413932059910912159821475625455588602145568653666618374769351419628656289156085217947167587593220487683200402221487709270528824357600160573462053658476862032227018661611701977545577479838621612576725438934621787069379867573636720445488548137833636189164456563544060867721846892523302841344204865224495551301622563969149720366630886364341481331886535287068846310755009830238335628849245399292349814766137557054760344246189377005246938475120409465301646710554623807831217189481629303805415431477142652506942111523186883746341273161432889056802111753468237774894007746045781650313753831639167845029018848715408205253093502794980650081760410995416709484274840648809288842739124415975808558921959617638331440831577810911797390205466939398231011744617590649112831838962713376043146993283877576114538645643059933764978730676198956281103441776297122269820763896507394405602752011993666752916791405404818284496806029273268453483932589514682796974750817957663238248238843944179457105958272165087081808472523797514439858488744807966363186694307700561865398826375226323710569165163796462861263227292415396787748074311935529418067563649972036951481191511404904750079458113532006958040748426685134146464163458475912063424211373826189865738503542298559565670468096756847805252848506259276964000791971123798726873654750485081010814536117843312942444254785564434092713384531240781232383657726306989912021878788633683989142869210907774539326545294275202010679668374588497600379317599504707286902916398766098498489909315220172542331204173169432078500831653706902013482046624543397986927623966094428678352428425747777409224522582163845203115739861102452971980170452859615044307459038364754598943784802207444501881453010321915883030459960043963782116314038466543873239809452312703858958076021105250809822924239211279169004092677546373339406921269787815872303839486872123623923977010982321555820645215892245520556661750926946328351369793021930169539735347850271004566552998590466283503856403763801428726779576718470003948978496401274347397849450177690896172911813252728)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [100622044936080703285497732216820248740324783496773358831865700706459300731882872594115731262101633094,379282642461150710796080217377712472259726081494272359190579850484061100496927282060975223072487483224723807187089481,379282642461150710796080217377712472259726081494272359190579850484061100496927282060975213168967168941681607994095690,46299150691058436376474635910365292023892343932406293846506329404792570205263421549672991173596260149431046879307,379282642461150710796080217377712472259726081494272359190579850484061100496927282060975223072486155023117301544237132,949721497678330159592752026038872310710685184426066610510012004713614430209573959361444580104500416723023,529502941465026401534760790726021884074171727491978724703484456378405827089226672401557891180830827367290431873333328,8511596062154764362629770293210794457514732870763491536519834845053479818748850353678758826850385,408842113438283780263771515674900358519726187275011415473810050398454155235788755241355137340274383496494159300245586,949721497611511304502381740618427311481540934650744582509573563410366346601401667864298268402016302053459,592774346837,3288119871729151351594240882861,4679299420635788317194386453828653646224967344189415328973596014623717140585589606317197826597654479839017135,13630561720018453131251348653979830,5215248346573636838615266902276301003726761267370112801936580082002172904950965644280289725913687408458768886420811659447,939058338617239503355613402259051138385593835945043544860875886626757853309861889979116353108381043784341708544165974703058521790139056439539900,1039013191181001509110079273640859486566016505814469457472855823872086846131762162118745503937,454392716773027686794487137568610811079785691544421670733521451938362453181200637901242829750843573011924701388323017,8511596062154764362629769409692902254987540839833406612256008223953801375460479289191795544668363,69726994941171829658781652055238931464862213180139125928582698431231095123178205873461474405484968140,36835133924359249272897684514322638,72302214167530317875666972538533184993600863032727039200343696683711755500380133746211318980805452809303935269071,38332820853848377894456413829946567055210908528390242013260734739608629129679321706416972993063120124461084424400,64636571177356526219835700410096398480174221679920213744730995896114129910907209814682662806606026472177218468049,8511596062154764362629769409773782093181064850800750638797294484778436795489836771449242321533139,38332820853848377894533826667967121040740786186315417184886885584474264947675011868067221196286074916707709860058,41650803200400625531597910581861819934775593754643232841324207192485408383796575045209226461908837528588301820616731604203746,2824649826625990995847872981320391148996864488510382844773376768043744313952601473601584399819104837668058733615327066343,58464347726363382975652953351218050087389963303144,6752631129017328609810820483647008585160627211514407776670874174974557372223051131225317300251051826348144873,115375427704415945517887034222227766594347769580999966911473949052933696389940103387103767309607091099789509896916508929642927176779475040497,91052823015155026116368034973180655253739626368145599800018319118081686862823737424911202698068605236,69726994941171829658663071003983345455056756791646604781338576148998338103829348548665662945110374726,777481973821214365019174712628162267220020069571023593761708716647729023651295936940235586001010890416903977986951286948060817723638065639045481,3712298222218365823542095196696426480797700854795428427313852837334689268254495035099908752212438650208980091867179891086,21156363473349372532874462417335585450562588575328265299672379441134638280830246736157500656706177459759003521400158654937507,38332820853848377894456413829764330669874932497079664311177833890699895621202757694497955742580479257349260949936,15083611683224462463519177922392998820104045124334596639724071566249576182487003937098739037808889062172689012075392063973329228435405238,307777445284534663218400036424898081743369291699366762048278614832227989752488341082689077748043289041410434814688115810269038819846287903474592540655102213685201975755,172635677713451532995096359307868804601025770736402028736839333193471569533862125429822886179146009704518183569160552669618747869,3349169333112394303121731563133502935970085977678818870817104449841063361078735338033383473481024959508841498812872767969,21073691127130314086315473548557505234124686354133724535149766331764635701955002674129246803836659600919874621407015506917870,69726994941171829658663071003983345455056756791646604781338576148998338103829348548521527963946170863,23139531379720118237985775462976615767613139569491798374511689109925778095799940596041031033624334007830249353843798809098750,76835693304065448607946770496916116393754570493130879627890414544308412370572394409249889787266054655]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 3661113254822155502208567708488364479908736782172064709878760603260347517003527118062933194335877887895241764222222368629623191781239651663413835518247479123571846960358335146199265644012193188742300798077506252007780368228520364089595824907790902835069225566273348491182706780461805447323680296767037938651050880170028547171807322901084418980923535544789743349833437003751449743108890124369048283348610248326068582991838353286183043941775147385421342424268127043785559366235807442814738730171537494711059315715364572446060951907748958752483768022776553076030306912911749208325561953090563045743926926222039796956080308214482904199073572181744364770930860569705747873368961418968096078222139504408717416314991279930116024279427998643523456435762891626068616344088671163164215722396313740978372980400858097463657336736551882578076247081712213924706520726578322604435076405305005794127001119269827687135663082950476724753644437505030409419555736697211800649836349569928659648816088582700672027447428654415722373897911389081949981099790507233771097797301014167911071337523369244732378293986081073145309256627089343990836033113553105909646304729885244354783803560631348521976705156126607060320739887426956764385700915568793822488945301972642643479737231114423566803562345348361101609546954423172431238594275918626796243602274207937140919671185428034510383105878936162041580462210206355649182742030681544959655185461397951555099335027908045269893511700308311507120197196770326881505490385776073231759084738935511595977486643142475940727454113519131859853899017142705269890048451769476681150116621067709184085726379840655375099048225902588516028630912011186049403898485277660530951623374440070141699712053679156519366973103262413525081632245370161992236890281526159805587494259371395810785445123767903233104258440088594866377687978587413802644295476686624010728464295349366015170082700257348927348463217301236184583565389371154037846254758282358270570143988453625449407982267208466416425045543836890523132906804730939493877493970917788591828560603357492662788544616456398703416655876757965859579197270677402781146570390712319274352297632834938519234487466939041542439269413426318132363939723972528522777846143987922585199932651444153601313546523425942863566364735807141032739888939760606780820186193193162806781491278366089853872315784194401840810714171200343558314709394655943004489189069338827202182491926665211406151235969956215014124208312087789384459850685576797191488963237613864221821115202145133755142511807171506515546287433639890662655905248632421544758301538206211390437461394759523413023175674204563611065032565219837464242887598330480514074542075145664856828414688702710877678998481029192626351763300063695108957412840501961351702051391430513575720427736276667542824288821741339242770805021765171981915734482214425894730055673964085966743995147642374924096890372911548530742124416037840547500003834538228705963623333376205398049284478386646277855973140248750822894685829011634201)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [70652491786216271687013612572600140167172394931073487158465445334223191943763051891742926633842171604408886278808,38483200975587119394058444484250333932624799199099107906970964125011551165544672856309087996763073263119743695586,571203542558079628563767877670964387559756875670821217396580384866842513367092238719271279866166716250911,4277371013021358279399347552662309912725378529001446541267492016655403203171279509376167167239892751584481129262401829666,1077386947982464997107788400024425681108486567593082752994342588596232379419804858120191895287014770195237,69726994941171829658663071003983345455056756791646604781338576148998338103829348548665662945110375206,55467860934207481298155168160230811899387901799856160978213067863569635398095780993804056366069645990992722115367,69726994941171829658663071003983224127068629053755400870662958275954059234966073728840651295797918504,6752631129017328609810820483647008584277136274320627992527394014109330244586809177589803481780936421710871495,364891016602753973373570312094910692297,76773019574051091914316065370547488721688772296582306819796559525414139628437566356013428973865188307044595036561332731015106845178885817543271452084867355427828037998631903492263619164076231058917301400891663792372365315295598233986410914049262369084070151562836991]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 39573476741307838814061266728640306098240707954177099543533147495855643023929157197673185502670053307336308336468684200755179160336198494754927073553258580687103904277018702158616633216050390111223501802271156846124190158717546784647173239727845566347876186189018414046724750297352248983661636332587545572261804937615238042504385280194240594869754914964400391838172951483390127696723856013623582131843098928075587364216152379151547633284055855097509477250884361336627304002637563668194689104079416380956363350977686324036079596546740888684436855578352350357670738848620336513318759746498184906119222132785789148200519243085162646357657187652093145059279575147870215836456019039060872513857361764172119241877526110904249428304713990578581333679529983812788135223967787932885630488966951013555982426382323788838591958200887606418208683617601605311602593364841867615442378598682407809932355334384360666297091610414343736086325912412515765760541801539944504327249828734123894178298579995664648235304989062368406644979281647430553176392000792457868167717397768864287807407810932936665455020262320705800776455902305736380852689061461207247482975109168127001789706714999136161524300192707827536914599337173887367878635520110767591217558625441374379654011441074476588429392812335956633793931670205153183197481673531560922056311402481149676284492840936508426125533562598949421077850651603523897829642130554886355659902964937771176657366411455543625310646402758106518409091937230169480771301453530768066807352320818119483434013197272770664432546301944002104424170336537440694147128218012232784338133611644254785236266335853561418938554742045987239690381603939491204562245953576089267706321899145513039390116647361442534182826214696596725588105878942865279892591136418024789477351730812351261995212770698761412561023959321502750459707584933027553359137743858767575295794396610671817608546883604268363197152713407523559339555552939098585904619373773803775850846370998654091549614034281371020764190912075844178317175648354103646775528663612621300319487522948861857894430061064977461842977143835408706829475190294070840617271020527190281705640397064307239578842017058816831167683912432876802388258415636897159713598825413949590050084041913492087501360774396261159136762771308687135085324217525781619451728619094494185925941453311007208994782309552692944623400010850379064748532404218013546674432594477101125186875206814949034152115824388582217373015432419793745115111132034369998793235485657136836210414632577141090006920902944561626767634355982227043339798904024283997579325210539559606024817283118272074064771450406192435556358880469888002529992306403167066160607689540141168863297724862595774982070619794537335166670510716693838781293670158902838479680057489476631772295520734159704844625789686101257270291627908205)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [126832664939087098280038973833112730293703186744930353695416841915149556823120090146913660]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 381 s22 15360 (Replay.Compact.unpack 381 15360 823686653982521137932311741981735740999475320135713046097548373367584534887416238224815641007638254125727422984418508874384254183076467949138554047280825890106469427327526142641003109270468065958446039769142236266816539471912118042759151579707460519207807341744498861643408931726065303090302576248896364566966960603276112649159794797299150722882033991824715804351730449168309520006160863998508277259497334414484368972762618876203655225656366859879338025161508172684121636087978271801144537311579405570939090147291217440686573422339055657530373463428794169337537388564138222398904929824848302388355727944512341165840536053610985185814731621949698707902101994301239061736791611350040138775220742010112218438879036864415180280391785914130342903207131017873812357053072068243220639157530000998368102952153624123904941979194969926831583733801762904789965955986824831730970780177955248256165061264038758327224182173344130188257935739456057142657234363984035019980093249798717079399320987375862552060541683918380583390677765737456336856780750852660990681520809432829285584530790045957211972713660958271655037310994286886337183098053592884986870376412678196893716231456382132923486348682733847994220462693451525159815925591157403082433812978392363132207357913540560076919295226246716431278146820821591829280468880304087818740436307679619234827319131749737719762110889735991127892500501608905048761863595510188399680748685296198970325332208886444948387358438522069778445801493897866191457637727456532490033879334046153429440512527417692640143067166008024164142468033272843145935527863542292985958209793911549226164322773597670445147278579170180348112236616720211887767878749529026126183131602729829761430919467961674494701588024798197855486760943345244386385054847829998087824487882437812069721222813990946446852331718104559178661391192739468584886428022408563940670704344957271954884240009742841985968287221195242492685832133505037957994221095762538789517693581272408941241843709019033544128382217898486887181161288120981961171821041777726055095431338001361022142063909652291916794821927767220)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228279585477479987096852256450762053692305442604504110116110344 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15740
  rw [show get s23 15740 = 62419173374090228279585477479987096852256450762053692305442604504110116110344 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228279585477479987096852256450762053692305442604504110116110344)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b96 : f 96 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228279585477479987096852256450762053692305442604504110116110344 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228279585477479987096852256450762053692305442604504110116110344 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=73 ∨ z.val=77 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=182 ∨ z.val=193 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b60,b61,b62,b65,b76,b77,b80,b86,b91,b96,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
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
  have b96 : total t p u 96 = true := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018749857795) (leaf 72022507954179)) (.fork (leaf 72018749874179) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 8246941245443))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4260103)) (.fork (leaf 13745036271623) (.fork (leaf 13745036271621) (leaf 653673446877058986333161201668)))) (.fork (.fork (leaf 653673446877058986332691415044) (leaf 18143619719177)) (.fork (leaf 4227337) (.fork (leaf 4342025) (leaf 4374793))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12, 20, 36, 68] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 663578176264681548157429039108) (leaf 4243725))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958600925356526526474)) (.fork (leaf 44535522664463) (.fork (leaf 4210959) (leaf 4260111))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44532435656719) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4342033))) (.fork (leaf 4374801) (.fork (leaf 29139004497941) (leaf 29138736029701))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 683387635040034771392100712452) (leaf 4227349)))) (.fork (.fork (leaf 4276501) (.fork (leaf 4342037) (leaf 48930482233365))) (.fork (leaf 84114854322197) (.fork (leaf 84118612418581) (leaf 84118612484121))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 51129505521691))) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 4325661))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342045) (leaf 34636831121435)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 18143888220177))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 713101823203087120943374598160) (.fork (leaf 4227361) (leaf 4292897))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 32438747504683) (leaf 95111044505643))) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243757) (leaf 4358445)) (.fork (leaf 4374829) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 4374831)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 4276531) (.fork (leaf 4374835) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4227381))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4374837)))) (.fork (.fork (leaf 34638441930775) (.fork (leaf 34638307680295) (leaf 34638307680279))) (.fork (leaf 65425170161715) (.fork (leaf 100609542250547) (leaf 35738356228151))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528439902263) (leaf 66524279136309)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 772530199529254877038446444568) (.fork (leaf 70926620696633) (leaf 4358457))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34638710399003) (leaf 34638576115739)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 35738222026797)))) (.fork (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 33538661785629))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 31, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326))) (.fork (leaf 787387293610801321311109300254) (.fork (leaf 4358463) (leaf 792339658304644127970357018656))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430859288579) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)))) (.fork (.fork (leaf 51132995575877) (leaf 4227397)) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 50033081294923))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 51132458688581))) (.fork (leaf 51132727140365) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325))) (.fork (leaf 4342093) (.fork (leaf 4391245) (leaf 61029271330891))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61028197556239) (leaf 61029271330831)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 53332689952847) (leaf 62129856716879)))) (.fork (.fork (leaf 4211023) (.fork (leaf 53331750412365) (leaf 62127843434573))) (.fork (leaf 44535523155985) (.fork (leaf 62128917192783) (leaf 53331750412305))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62127843434513) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192721)))) (.fork (.fork (leaf 51133264076869) (leaf 51133264076821)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557166928214507540) (leaf 53332555800661))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528305946709) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 53332690018391) (leaf 66528440164439)))) (.fork (.fork (leaf 4211031) (.fork (leaf 53332287348821) (leaf 66526426882133))) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 851768032564776548909739212824)))) (.fork (.fork (leaf 4342105) (.fork (leaf 52233044189211) (leaf 51133398212635))) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 67626341195803))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817045) (.fork (leaf 68725987057755) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 861672762837928402911926845468) (leaf 861672761804897222335639683100)))) (.fork (.fork (leaf 4391261) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 53332690001999) (leaf 53332690001951))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332689936415) (leaf 53332555800609)) (.fork (leaf 53332555735073) (.fork (leaf 53332287299617) (leaf 70925010280481)))) (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))) (.fork (.fork (leaf 4391265) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391267) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 881482221023039860632889884708) (leaf 4243813)))) (.fork (.fork (leaf 4358501) (.fork (leaf 61029942616163) (leaf 65428391780451))) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 891386950410702958152473182248))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926621089897) (leaf 4260201)) (.fork (leaf 4276585) (.fork (leaf 67627415068771) (leaf 61030076801099)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 62129722712109) (.fork (leaf 62129722662957) (leaf 68727060930605))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 68726792233005) (.fork (leaf 62129856929871) (leaf 62129856929839)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006))) (.fork (leaf 4260207) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 65428660183091) (leaf 67627683438643)))) (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 66528440377431)))) (.fork (.fork (leaf 66528440377399) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 926053502972486242928262037558) (leaf 4211063))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358519) (leaf 66528440295481)) (.fork (leaf 66528306077785) (.fork (leaf 66528306077753) (leaf 66527500640313)))) (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4358521)))) (.fork (.fork (leaf 4391289) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4235779) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345)))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4505989) (.fork (leaf 4538757) (leaf 4571525))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4571527) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 88520954880137) (.fork (leaf 128106594902153) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 114912857825423) (leaf 131405532487823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4571535) (leaf 88520417992841)))) (.fork (.fork (leaf 114909770817673) (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392))) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 123709085196433) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189))) (.fork (leaf 119311307055253) (.fork (leaf 134704470073493) (leaf 4440469))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522389) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 118209782161559) (leaf 101717107744919)))) (.fork (.fork (leaf 88520954929301) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 106115288539289) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4571545) (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 88521223397525)))) (.fork (.fork (leaf 88521223397517) (leaf 1020129090227928585098253926428)) (.fork (leaf 88521357615247) (.fork (leaf 105014032031887) (leaf 122608365592731))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 88521223381137)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 106113677893777))) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 106113677861009))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 141302345244833) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 101717107876007) (leaf 128104447402149))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 129204361732267))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 129205167038635) (leaf 1054795642494563965795006758954)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 97318390292525)))) (.fork (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 93, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 105015105872015))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 131403384938639) (.fork (leaf 131404458745903) (leaf 131403384741935)))) (.fork (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756)))) (.fork (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522421) (leaf 4555189)) (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 100617327796375)))) (.fork (.fork (leaf 135801968418983) (.fork (leaf 105015642742935) (leaf 135802505322663))) (.fork (leaf 135801968320663) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 106115691389111)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 106115288719541)))) (.fork (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 106115288604825))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (.fork (leaf 106115557187757) (leaf 103916399665325)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 106115691405495))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 106115691389089)))) (.fork (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4571585) (leaf 4596271))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1119166712108040133912984830020) (leaf 114912724066501)) (.fork (leaf 119311307448517) (.fork (leaf 121510330736837) (leaf 4424133)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 4456903) (.fork (leaf 4587975) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 119310502125705) (leaf 119311039013061))) (.fork (leaf 128107132035269) (.fork (leaf 128107668906181) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 120410416455883))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4587979) (leaf 121509793849541)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 122609439695047) (leaf 131405532717255)))) (.fork (.fork (leaf 122609439694991) (.fork (leaf 122609439662223) (leaf 131405532684431))) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (.fork (leaf 4489679) (leaf 114912858317001)))) (.fork (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4522451) (leaf 121510330671253)))) (.fork (.fork (leaf 121510330671189) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440533) (leaf 135804653068487)) (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 123709622509781) (leaf 119311441764553)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 123709622509721))) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 122610379350171))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 123709890977997)))) (.fork (.fork (leaf 121510733455565) (.fork (leaf 139103053766861) (leaf 123709890928845))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103053717709))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053652125)) (.fork (leaf 1178595087880760525202285363292) (.fork (leaf 1178595087991454503742496538716) (leaf 141304224555229)))) (.fork (.fork (leaf 4424157) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025097375))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141302345490593) (leaf 141302345474209)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 129208120270947) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 128108608430249))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 1208304440598833875863278780520) (leaf 141303956250857))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 129207851638955)))) (.fork (.fork (leaf 132507057873069) (.fork (leaf 130307900154029) (leaf 132507057823917))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 1223161534422098876556561989742) (leaf 4456943))) (.fork (leaf 4588015) (.fork (leaf 141303419363565) (leaf 141303419347177))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4489713))) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028069))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 1238016210652010589123188785268))) (.fork (leaf 1238015001726190974494014079092) (.fork (leaf 1238016210762704572061983604852) (leaf 141304224751861))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424181) (leaf 4473333)) (.fork (leaf 4588021) (.fork (leaf 136905775538359) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 135805995245751) (leaf 1247920940039696207939779362936))) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177612408))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424185) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4588025)))) (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (leaf 139105067163867) (.fork (leaf 139105067163835) (leaf 139105067163771))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 138005018271867) (.fork (leaf 138004481663099) (leaf 138004481400955)))) (.fork (.fork (leaf 141304224768245) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4440573) (leaf 4465183))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (.fork (leaf 141304224751809) (leaf 141304224686305)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1267728283084202655529647472768) (leaf 1267728283084220674327277207680)) (.fork (leaf 1267728283084220674327277469824) (.fork (leaf 4424193) (leaf 4456961)))) (.fork (.fork (leaf 4489729) (.fork (leaf 4522497) (leaf 4555265))) (.fork (leaf 4588033) (.fork (leaf 1089541) (leaf 1105927))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717))) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1515577))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069)))) (.fork (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 84122370514961)))) (.fork (.fork (leaf 96216998600721) (.fork (leaf 99515533533201) (leaf 137998441078801))) (.fork (leaf 96217535471641) (.fork (leaf 98416558759961) (leaf 99516070404121))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 11 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138000722780211) (leaf 117110135758901)) (.fork (leaf 138000991215671) (.fork (leaf 138003004481621) (leaf 138003138699351)))) (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 13422362635) (leaf 13825064971))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825564750) (leaf 14228217940)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16643981323) (leaf 16912572540))))) :=
  ⟨⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 4 0 42 0 (by decide)),⟨(jointC h 4 1 42 0 (by decide)),(jointC h 4 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 139647641436176)))) (.fork (.fork (leaf 17046855806) (.fork (leaf 11677319203) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12886237248) (leaf 13825064995))))) :=
  ⟨⟨⟨(jointC h 4 0 62 0 (by decide)),(jointC h 4 1 62 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 62 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14227767331) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 16107462768) (leaf 16644333688)))) (.fork (.fork (leaf 16912769148) (.fork (leaf 17046683683) (leaf 17046986878))) (.fork (leaf 98967723868206) (.fork (leaf 105564793733166) (leaf 13087653934))))) :=
  ⟨⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 47 0 (by decide))⟩,⟨(jointC h 16 1 47 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 16 0 62 0 (by decide)),(jointC h 16 1 62 0 (by decide))⟩⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 131953073193006)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 109963242962996))))) :=
  ⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 47 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 22 0 62 0 (by decide))⟩⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 136351522422836) (leaf 138550545711156)))) (.fork (.fork (leaf 139650057355316) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))))) :=
  ⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 47 0 (by decide)),⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 62 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123158187999296) (leaf 131954281152576)) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 139650862661696)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027))) (.fork (leaf 15033172035) (.fork (leaf 16107724912) (leaf 16913031292))))) :=
  ⟨⟨⟨(jointC h 31 0 47 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 31 0 59 0 (by decide)),⟨(jointC h 31 0 61 0 (by decide)),(jointC h 31 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩,⟨(jointC h 32 0 47 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17046683715) (leaf 17047249022)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 131954818023496)))) (.fork (.fork (leaf 139651399532616) (.fork (leaf 113263388508236) (leaf 131955086458956))) (.fork (leaf 139651667968076) (.fork (leaf 116562057658446) (leaf 117661569302606))))) :=
  ⟨⟨⟨(jointC h 32 0 62 0 (by decide)),(jointC h 32 1 62 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 62 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩,⟨(jointC h 37 0 62 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 139651802185806) (leaf 117661971955796)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 136353669906516) (leaf 139652204838996))) (.fork (leaf 131955757547606) (.fork (leaf 136353804124246) (leaf 138552827412566))))) :=
  ⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 38 0 62 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 47 0 (by decide)),⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 62 0 (by decide))⟩⟩,⟨(jointC h 42 0 55 0 (by decide)),⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139652339056726) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 139654083887216) (.fork (leaf 139654620758136) (leaf 139654889193596))))) :=
  ⟨⟨⟨(jointC h 42 0 62 0 (by decide)),(jointC h 47 0 55 0 (by decide))⟩,⟨(jointC h 47 0 59 0 (by decide)),⟨(jointC h 47 0 61 0 (by decide)),(jointC h 47 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩,⟨(jointC h 55 0 62 0 (by decide)),⟨(jointC h 59 0 62 0 (by decide)),(jointC h 61 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236427) (leaf 2465803)) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (leaf 2727947) (.fork (leaf 2891787) (leaf 2891915))) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3088395))))) :=
  ⟨⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 37 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3121163) (leaf 3121291)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481611)))) (.fork (.fork (leaf 3481739) (.fork (leaf 3514507) (leaf 3530891))) (.fork (leaf 3580043) (.fork (leaf 3678347) (leaf 3743883))))) :=
  ⟨⟨⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 1 61 0 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩,⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 21543125008) (leaf 24764350480)))) (.fork (.fork (leaf 25569656848) (.fork (leaf 27448705040) (leaf 33354285072))) (.fork (leaf 3481747) (.fork (leaf 2465827) (leaf 2482211))))) :=
  ⟨⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 61 0 (by decide)),⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2727971) (.fork (leaf 2891811) (leaf 3022883)))) (.fork (.fork (leaf 3121187) (leaf 3121315)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635))))) :=
  ⟨⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 1 61 0 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3579939) (.fork (leaf 3580067) (leaf 3596451)))) (.fork (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 3940515))) (.fork (leaf 4071587) (.fork (leaf 4136995) (leaf 4137123))))) :=
  ⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 0 25 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 0 59 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543370798) (leaf 23690854446)) (.fork (leaf 24764596270) (.fork (leaf 25569902638) (leaf 27448950830)))) (.fork (.fork (leaf 28522692654) (.fork (leaf 33891401774) (leaf 18322194484))) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 23690903604))))) :=
  ⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 19 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩,⟨(endpointC h 25 0 22 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764645428) (leaf 25569951796)) (.fork (leaf 26912129076) (.fork (leaf 28522741812) (leaf 30670225460)))) (.fork (.fork (leaf 32280838196) (.fork (leaf 18322292800) (leaf 23691001920))) (.fork (leaf 24764743744) (.fork (leaf 25570050112) (leaf 28522840128))))) :=
  ⟨⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 47 1 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩,⟨(endpointC h 31 0 55 0 (by decide)),⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670323776) (leaf 32280936512)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699)))) (.fork (.fork (leaf 2728003) (leaf 2891843)) (.fork (leaf 2891971) (.fork (leaf 3022915) (leaf 3121219))))) :=
  ⟨⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩,⟨(endpointC h 32 1 47 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3121347) (leaf 3285187)) (.fork (leaf 3350723) (.fork (leaf 3481667) (leaf 3481795)))) (.fork (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3678403))) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3793091))))) :=
  ⟨⟨⟨(endpointC h 32 1 61 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 1 11 1 (by decide)),⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940547) (leaf 4071619)) (.fork (leaf 4137155) (.fork (leaf 20335624264) (leaf 21543583816)))) (.fork (.fork (leaf 25570115656) (.fork (leaf 28522905672) (leaf 33891614792))) (.fork (leaf 21543632974) (.fork (leaf 23691116622) (leaf 24764858446))))) :=
  ⟨⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 1 59 1 (by decide)),⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 61 0 (by decide)),⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25570164814) (leaf 27449213006)) (.fork (leaf 28522954830) (.fork (leaf 30670438478) (leaf 32281051214)))) (.fork (.fork (leaf 33354793038) (.fork (leaf 22348988500) (leaf 24764907604))) (.fork (leaf 25570213972) (.fork (leaf 28523003988) (leaf 32281100372))))) :=
  ⟨⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 41 0 37 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩,⟨(endpointC h 41 0 61 0 (by decide)),⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543698518) (leaf 22349004886)) (.fork (leaf 24764923990) (.fork (leaf 25570230358) (leaf 27449278550)))) (.fork (.fork (leaf 28523020374) (leaf 20335820896)) (.fork (leaf 20738474080) (.fork (leaf 21543780448) (leaf 22349086816))))) :=
  ⟨⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 37 0 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 47 0 22 0 (by decide))⟩,⟨(endpointC h 47 0 25 0 (by decide)),⟨(endpointC h 47 0 31 0 (by decide)),(endpointC h 47 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24765005920) (leaf 25301876832)) (.fork (leaf 25570312288) (.fork (leaf 26107183200) (leaf 27449360480)))) (.fork (.fork (leaf 28523102304) (.fork (leaf 28925755488) (leaf 29328408672))) (.fork (leaf 30133715040) (.fork (leaf 33891811424) (leaf 20738605168))))) :=
  ⟨⟨⟨(endpointC h 47 0 55 0 (by decide)),(endpointC h 47 0 59 0 (by decide))⟩,⟨(endpointC h 47 0 61 0 (by decide)),⟨(endpointC h 47 0 1 1 (by decide)),(endpointC h 47 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 19 1 (by decide)),⟨(endpointC h 47 0 22 1 (by decide)),(endpointC h 47 0 25 1 (by decide))⟩⟩,⟨(endpointC h 47 0 31 1 (by decide)),⟨(endpointC h 47 0 59 1 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543911536) (leaf 23691395184)) (.fork (leaf 25302007920) (.fork (leaf 25570443376) (leaf 26912620656)))) (.fork (.fork (leaf 27449491568) (.fork (leaf 28523233392) (leaf 30670717040))) (.fork (leaf 20336017528) (.fork (leaf 21543977080) (leaf 22349283448))))) :=
  ⟨⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩,⟨(endpointC h 55 0 59 0 (by decide)),⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 11 1 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩⟩,⟨(endpointC h 59 0 22 0 (by decide)),⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691460728) (leaf 24765202552)) (.fork (leaf 26912686200) (.fork (leaf 27449557112) (leaf 28523298936)))) (.fork (.fork (leaf 28925952120) (.fork (leaf 29328605304) (leaf 30133911672))) (.fork (leaf 30670782584) (.fork (leaf 32281395320) (leaf 33355137144))))) :=
  ⟨⟨⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩,⟨(endpointC h 59 0 7 1 (by decide)),⟨(endpointC h 59 0 11 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 22 1 (by decide)),⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩⟩,⟨(endpointC h 59 0 35 1 (by decide)),⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322784380) (leaf 21544009852)) (.fork (leaf 24765235324) (.fork (leaf 26107412604) (leaf 28523331708)))) (.fork (.fork (leaf 28925984892) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 31073468540) (leaf 31610339452))))) :=
  ⟨⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 55 0 (by decide)),⟨(endpointC h 61 0 1 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32281428092) (leaf 33355169916)) (.fork (leaf 18322800766) (.fork (leaf 20201848958) (leaf 20336066686)))) (.fork (.fork (leaf 20738719870) (.fork (leaf 21544026238) (leaf 22349332606))) (.fork (leaf 22483550334) (.fork (leaf 22886203518) (leaf 23691509886))))) :=
  ⟨⟨⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩,⟨(endpointC h 62 0 7 0 (by decide)),⟨(endpointC h 62 0 21 0 (by decide)),(endpointC h 62 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 25 0 (by decide)),⟨(endpointC h 62 0 31 0 (by decide)),(endpointC h 62 0 37 0 (by decide))⟩⟩,⟨(endpointC h 62 0 38 0 (by decide)),⟨(endpointC h 62 0 41 0 (by decide)),(endpointC h 62 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23959945342) (leaf 24765251710)) (.fork (leaf 25302122622) (.fork (leaf 25570558078) (leaf 26107428990)))) (.fork (.fork (leaf 26912735358) (.fork (leaf 27449606270) (leaf 27718041726))) (.fork (leaf 28523348094) (.fork (leaf 28791783550) (leaf 28926001278))))) :=
  ⟨⟨⟨(endpointC h 62 0 49 0 (by decide)),(endpointC h 62 0 55 0 (by decide))⟩,⟨(endpointC h 62 0 59 0 (by decide)),⟨(endpointC h 62 0 61 0 (by decide)),(endpointC h 62 0 1 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 7 1 (by decide)),⟨(endpointC h 62 0 11 1 (by decide)),(endpointC h 62 0 13 1 (by decide))⟩⟩,⟨(endpointC h 62 0 19 1 (by decide)),⟨(endpointC h 62 0 21 1 (by decide)),(endpointC h 62 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328654462) (leaf 29462872190)) (.fork (leaf 30133960830) (.fork (leaf 30670831742) (leaf 30939267198)))) (.fork (.fork (leaf 31073484926) (.fork (leaf 31476138110) (leaf 32281444478))) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670))))) :=
  ⟨⟨⟨(endpointC h 62 0 25 1 (by decide)),(endpointC h 62 0 26 1 (by decide))⟩,⟨(endpointC h 62 0 31 1 (by decide)),⟨(endpointC h 62 0 35 1 (by decide)),(endpointC h 62 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 38 1 (by decide)),⟨(endpointC h 62 0 41 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩⟩,⟨(endpointC h 62 0 55 1 (by decide)),⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72022507954179)) (.fork (leaf 72018749874179) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 8246941245443)))))) (.fork (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4260103)) (.fork (leaf 13745036271623) (.fork (leaf 13745036271621) (leaf 653673446877058986333161201668)))) (.fork (.fork (leaf 653673446877058986332691415044) (leaf 18143619719177)) (.fork (leaf 4227337) (.fork (leaf 4342025) (leaf 4374793))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 663578176264681548157429039108) (leaf 4243725))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958600925356526526474)) (.fork (leaf 44535522664463) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 44532435656719) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4342033))) (.fork (leaf 4374801) (.fork (leaf 29139004497941) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 683387635040034771392100712452) (leaf 4227349)))) (.fork (.fork (leaf 4276501) (.fork (leaf 4342037) (leaf 48930482233365))) (.fork (leaf 84114854322197) (.fork (leaf 84118612418581) (leaf 84118612484121))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 51129505521691))) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 4325661)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342045) (leaf 34636831121435)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 18143888220177))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 713101823203087120943374598160) (.fork (leaf 4227361) (leaf 4292897)))))) (.fork (.fork (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 32438747504683) (leaf 95111044505643))) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4358445)) (.fork (leaf 4374829) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 4374831)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))))) (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 4276531) (.fork (leaf 4374835) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4374837)))) (.fork (.fork (leaf 34638441930775) (.fork (leaf 34638307680295) (leaf 34638307680279))) (.fork (leaf 65425170161715) (.fork (leaf 100609542250547) (leaf 35738356228151))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528439902263) (leaf 66524279136309)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 772530199529254877038446444568) (.fork (leaf 70926620696633) (leaf 4358457))))) (.fork (.fork (.fork (leaf 34638710399003) (leaf 34638576115739)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 35738222026797)))) (.fork (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 33538661785629)))))) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326))) (.fork (leaf 787387293610801321311109300254) (.fork (leaf 4358463) (leaf 792339658304644127970357018656))))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430859288579) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)))) (.fork (.fork (leaf 51132995575877) (leaf 4227397)) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 50033081294923))))) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 51132458688581))) (.fork (leaf 51132727140365) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))))) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325))) (.fork (leaf 4342093) (.fork (leaf 4391245) (leaf 61029271330891))))) (.fork (.fork (.fork (leaf 61028197556239) (leaf 61029271330831)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 53332689952847) (leaf 62129856716879)))) (.fork (.fork (leaf 4211023) (.fork (leaf 53331750412365) (leaf 62127843434573))) (.fork (leaf 44535523155985) (.fork (leaf 62128917192783) (leaf 53331750412305)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192721)))) (.fork (.fork (leaf 51133264076869) (leaf 51133264076821)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557166928214507540) (leaf 53332555800661))))) (.fork (.fork (.fork (leaf 66528305946709) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 53332690018391) (leaf 66528440164439)))) (.fork (.fork (leaf 4211031) (.fork (leaf 53332287348821) (leaf 66526426882133))) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073)))))) (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 851768032564776548909739212824)))) (.fork (.fork (leaf 4342105) (.fork (leaf 52233044189211) (leaf 51133398212635))) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817045) (.fork (leaf 68725987057755) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 861672762837928402911926845468) (leaf 861672761804897222335639683100)))) (.fork (.fork (leaf 4391261) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 53332690001999) (leaf 53332690001951))))) (.fork (.fork (.fork (leaf 53332689936415) (leaf 53332555800609)) (.fork (leaf 53332555735073) (.fork (leaf 53332287299617) (leaf 70925010280481)))) (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))) (.fork (.fork (leaf 4391265) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4391267) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 881482221023039860632889884708) (leaf 4243813)))) (.fork (.fork (leaf 4358501) (.fork (leaf 61029942616163) (leaf 65428391780451))) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 891386950410702958152473182248)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926621089897) (leaf 4260201)) (.fork (leaf 4276585) (.fork (leaf 67627415068771) (leaf 61030076801099)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 62129722712109) (.fork (leaf 62129722662957) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 68726792233005) (.fork (leaf 62129856929871) (leaf 62129856929839)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006))) (.fork (leaf 4260207) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 65428660183091) (leaf 67627683438643)))) (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 66528440377431)))) (.fork (.fork (leaf 66528440377399) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 926053502972486242928262037558) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4358519) (leaf 66528440295481)) (.fork (leaf 66528306077785) (.fork (leaf 66528306077753) (leaf 66527500640313)))) (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4358521)))) (.fork (.fork (leaf 4391289) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875))))) (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345)))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4505989) (.fork (leaf 4538757) (leaf 4571525))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4571527) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 88520954880137) (.fork (leaf 128106594902153) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 114912857825423) (leaf 131405532487823))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4571535) (leaf 88520417992841)))) (.fork (.fork (leaf 114909770817673) (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392))) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 123709085196433) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189))) (.fork (leaf 119311307055253) (.fork (leaf 134704470073493) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4522389) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 118209782161559) (leaf 101717107744919)))) (.fork (.fork (leaf 88520954929301) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 106115288539289) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4571545) (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 88521223397525)))) (.fork (.fork (leaf 88521223397517) (leaf 1020129090227928585098253926428)) (.fork (leaf 88521357615247) (.fork (leaf 105014032031887) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 88521223381137)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 106113677893777))) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 106113677861009)))))) (.fork (.fork (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 141302345244833) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 101717107876007) (leaf 128104447402149))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 129205167038635) (leaf 1054795642494563965795006758954)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 97318390292525)))) (.fork (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))))) (.fork (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 105015105872015))))) (.fork (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 131403384938639) (.fork (leaf 131404458745903) (leaf 131403384741935)))) (.fork (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756)))) (.fork (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 4522421) (leaf 4555189)) (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 100617327796375)))) (.fork (.fork (leaf 135801968418983) (.fork (leaf 105015642742935) (leaf 135802505322663))) (.fork (leaf 135801968320663) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542))))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 106115691389111)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 106115288719541)))) (.fork (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (.fork (leaf 106115557187757) (leaf 103916399665325)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 106115691405495)))))) (.fork (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 106115691389089)))) (.fork (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4571585) (leaf 4596271))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 1119166712108040133912984830020) (leaf 114912724066501)) (.fork (leaf 119311307448517) (.fork (leaf 121510330736837) (leaf 4424133)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927)))))) (.fork (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 4456903) (.fork (leaf 4587975) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 119310502125705) (leaf 119311039013061))) (.fork (leaf 128107132035269) (.fork (leaf 128107668906181) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 120410416455883)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4587979) (leaf 121509793849541)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 122609439695047) (leaf 131405532717255)))) (.fork (.fork (leaf 122609439694991) (.fork (leaf 122609439662223) (leaf 131405532684431))) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))))) (.fork (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (.fork (leaf 4489679) (leaf 114912858317001)))) (.fork (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4522451) (leaf 121510330671253)))) (.fork (.fork (leaf 121510330671189) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621))))) (.fork (.fork (.fork (leaf 4440533) (leaf 135804653068487)) (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 123709622509781) (leaf 119311441764553)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 123709622509721))) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 122610379350171))))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 123709890977997)))) (.fork (.fork (leaf 121510733455565) (.fork (leaf 139103053766861) (leaf 123709890928845))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103053717709))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053652125)) (.fork (leaf 1178595087880760525202285363292) (.fork (leaf 1178595087991454503742496538716) (leaf 141304224555229)))) (.fork (.fork (leaf 4424157) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 141302345490593) (leaf 141302345474209)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 129208120270947) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 128108608430249))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 1208304440598833875863278780520) (leaf 141303956250857))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 129207851638955)))) (.fork (.fork (leaf 132507057873069) (.fork (leaf 130307900154029) (leaf 132507057823917))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 1223161534422098876556561989742) (leaf 4456943))) (.fork (leaf 4588015) (.fork (leaf 141303419363565) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4489713))) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 1238016210652010589123188785268))) (.fork (leaf 1238015001726190974494014079092) (.fork (leaf 1238016210762704572061983604852) (leaf 141304224751861)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4473333)) (.fork (leaf 4588021) (.fork (leaf 136905775538359) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 135805995245751) (leaf 1247920940039696207939779362936))) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177612408))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4588025)))) (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (leaf 139105067163867) (.fork (leaf 139105067163835) (leaf 139105067163771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 138005018271867) (.fork (leaf 138004481663099) (leaf 138004481400955)))) (.fork (.fork (leaf 141304224768245) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4440573) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (.fork (leaf 141304224751809) (leaf 141304224686305)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))))) (.fork (.fork (.fork (.fork (leaf 1267728283084202655529647472768) (leaf 1267728283084220674327277207680)) (.fork (leaf 1267728283084220674327277469824) (.fork (leaf 4424193) (leaf 4456961)))) (.fork (.fork (leaf 4489729) (.fork (leaf 4522497) (leaf 4555265))) (.fork (leaf 4588033) (.fork (leaf 1089541) (leaf 1105927))))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717))) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1515577)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069)))) (.fork (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 84122370514961)))) (.fork (.fork (leaf 96216998600721) (.fork (leaf 99515533533201) (leaf 137998441078801))) (.fork (leaf 96217535471641) (.fork (leaf 98416558759961) (leaf 99516070404121))))) (.fork (.fork (.fork (leaf 138000722780211) (leaf 117110135758901)) (.fork (leaf 138000991215671) (.fork (leaf 138003004481621) (leaf 138003138699351)))) (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 13422362635) (leaf 13825064971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825564750) (leaf 14228217940)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16643981323) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 139647641436176)))) (.fork (.fork (leaf 17046855806) (.fork (leaf 11677319203) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12886237248) (leaf 13825064995)))))) (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 16107462768) (leaf 16644333688)))) (.fork (.fork (leaf 16912769148) (.fork (leaf 17046683683) (leaf 17046986878))) (.fork (leaf 98967723868206) (.fork (leaf 105564793733166) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 131953073193006)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 109963242962996)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 136351522422836) (leaf 138550545711156)))) (.fork (.fork (leaf 139650057355316) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 123158187999296) (leaf 131954281152576)) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 139650862661696)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027))) (.fork (leaf 15033172035) (.fork (leaf 16107724912) (leaf 16913031292)))))) (.fork (.fork (.fork (.fork (leaf 17046683715) (leaf 17047249022)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 131954818023496)))) (.fork (.fork (leaf 139651399532616) (.fork (leaf 113263388508236) (leaf 131955086458956))) (.fork (leaf 139651667968076) (.fork (leaf 116562057658446) (leaf 117661569302606))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 139651802185806) (leaf 117661971955796)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 136353669906516) (leaf 139652204838996))) (.fork (leaf 131955757547606) (.fork (leaf 136353804124246) (leaf 138552827412566))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139652339056726) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 139654083887216) (.fork (leaf 139654620758136) (leaf 139654889193596))))) (.fork (.fork (.fork (leaf 2236427) (leaf 2465803)) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (leaf 2727947) (.fork (leaf 2891787) (leaf 2891915))) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3088395)))))) (.fork (.fork (.fork (.fork (leaf 3121163) (leaf 3121291)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481611)))) (.fork (.fork (leaf 3481739) (.fork (leaf 3514507) (leaf 3530891))) (.fork (leaf 3580043) (.fork (leaf 3678347) (leaf 3743883))))) (.fork (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 21543125008) (leaf 24764350480)))) (.fork (.fork (leaf 25569656848) (.fork (leaf 27448705040) (leaf 33354285072))) (.fork (leaf 3481747) (.fork (leaf 2465827) (leaf 2482211))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2727971) (.fork (leaf 2891811) (leaf 3022883)))) (.fork (.fork (leaf 3121187) (leaf 3121315)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635))))) (.fork (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3579939) (.fork (leaf 3580067) (leaf 3596451)))) (.fork (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 3940515))) (.fork (leaf 4071587) (.fork (leaf 4136995) (leaf 4137123)))))) (.fork (.fork (.fork (.fork (leaf 21543370798) (leaf 23690854446)) (.fork (leaf 24764596270) (.fork (leaf 25569902638) (leaf 27448950830)))) (.fork (.fork (leaf 28522692654) (.fork (leaf 33891401774) (leaf 18322194484))) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 23690903604))))) (.fork (.fork (.fork (leaf 24764645428) (leaf 25569951796)) (.fork (leaf 26912129076) (.fork (leaf 28522741812) (leaf 30670225460)))) (.fork (.fork (leaf 32280838196) (.fork (leaf 18322292800) (leaf 23691001920))) (.fork (leaf 24764743744) (.fork (leaf 25570050112) (leaf 28522840128))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30670323776) (leaf 32280936512)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699)))) (.fork (.fork (leaf 2728003) (leaf 2891843)) (.fork (leaf 2891971) (.fork (leaf 3022915) (leaf 3121219))))) (.fork (.fork (.fork (leaf 3121347) (leaf 3285187)) (.fork (leaf 3350723) (.fork (leaf 3481667) (leaf 3481795)))) (.fork (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3678403))) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3793091)))))) (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 4071619)) (.fork (leaf 4137155) (.fork (leaf 20335624264) (leaf 21543583816)))) (.fork (.fork (leaf 25570115656) (.fork (leaf 28522905672) (leaf 33891614792))) (.fork (leaf 21543632974) (.fork (leaf 23691116622) (leaf 24764858446))))) (.fork (.fork (.fork (leaf 25570164814) (leaf 27449213006)) (.fork (leaf 28522954830) (.fork (leaf 30670438478) (leaf 32281051214)))) (.fork (.fork (leaf 33354793038) (.fork (leaf 22348988500) (leaf 24764907604))) (.fork (leaf 25570213972) (.fork (leaf 28523003988) (leaf 32281100372)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21543698518) (leaf 22349004886)) (.fork (leaf 24764923990) (.fork (leaf 25570230358) (leaf 27449278550)))) (.fork (.fork (leaf 28523020374) (leaf 20335820896)) (.fork (leaf 20738474080) (.fork (leaf 21543780448) (leaf 22349086816))))) (.fork (.fork (.fork (leaf 24765005920) (leaf 25301876832)) (.fork (leaf 25570312288) (.fork (leaf 26107183200) (leaf 27449360480)))) (.fork (.fork (leaf 28523102304) (.fork (leaf 28925755488) (leaf 29328408672))) (.fork (leaf 30133715040) (.fork (leaf 33891811424) (leaf 20738605168)))))) (.fork (.fork (.fork (.fork (leaf 21543911536) (leaf 23691395184)) (.fork (leaf 25302007920) (.fork (leaf 25570443376) (leaf 26912620656)))) (.fork (.fork (leaf 27449491568) (.fork (leaf 28523233392) (leaf 30670717040))) (.fork (leaf 20336017528) (.fork (leaf 21543977080) (leaf 22349283448))))) (.fork (.fork (.fork (leaf 23691460728) (leaf 24765202552)) (.fork (leaf 26912686200) (.fork (leaf 27449557112) (leaf 28523298936)))) (.fork (.fork (leaf 28925952120) (.fork (leaf 29328605304) (leaf 30133911672))) (.fork (leaf 30670782584) (.fork (leaf 32281395320) (leaf 33355137144))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 21544009852)) (.fork (leaf 24765235324) (.fork (leaf 26107412604) (leaf 28523331708)))) (.fork (.fork (leaf 28925984892) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 31073468540) (leaf 31610339452))))) (.fork (.fork (.fork (leaf 32281428092) (leaf 33355169916)) (.fork (leaf 18322800766) (.fork (leaf 20201848958) (leaf 20336066686)))) (.fork (.fork (leaf 20738719870) (.fork (leaf 21544026238) (leaf 22349332606))) (.fork (leaf 22483550334) (.fork (leaf 22886203518) (leaf 23691509886)))))) (.fork (.fork (.fork (.fork (leaf 23959945342) (leaf 24765251710)) (.fork (leaf 25302122622) (.fork (leaf 25570558078) (leaf 26107428990)))) (.fork (.fork (leaf 26912735358) (.fork (leaf 27449606270) (leaf 27718041726))) (.fork (leaf 28523348094) (.fork (leaf 28791783550) (leaf 28926001278))))) (.fork (.fork (.fork (leaf 29328654462) (leaf 29462872190)) (.fork (leaf 30133960830) (.fork (leaf 30670831742) (leaf 30939267198)))) (.fork (.fork (leaf 31073484926) (.fork (leaf 31476138110) (leaf 32281444478))) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,35421460036242077421574,36602195789739750887435,43893531317140859200334999466348557,62721974620447916003350,29856974738307892275596510602104856,29856945013238511299420266272559129,36348583872420101510567642270797853,200727545010089187232405967261389066272,204715715923834479875035254791665913892,252573765106094788093570493781053444134,2795589178279578608743152335584827031729545696354209435691,43567507215594198805125342282715181,42512821916204311943080085215842351,252573765106100831984798803976665862196,65041907921175605201674990179909239969990794612796,3763488851832612090560235606078,180786690887057399296261375476134842432,4536095224758256227553485590593,32886730854116157514563312765433374896712696565829,29856974738307891843248747082846284,40161567950068951842328705229721680,334986226631124635566015799560618381393,24502874215652748996693369538678867,38944762046103104174287087970193494,22068687851214777970012097658523738,40891873363221060489675871935041628,204715716399240931661029344854877540446,43567269502090665129625028923592801,36348583872420101366445856051204194,4753999269073820604872522731619,180786691055414826934773596026428461156,180786691055417244786286724495748370534,3169205089899514502266808701031,281811994949073091083036218040371122280,34400878286054996355003299541553259,139864739948,271180767299607057586199107654264819822,334986226631124635566015735788138664047,140940972145,145237708914,3644650234838908657026756776053,36602664120129122504826,281815159004971260743622292214492958845,3644650234838908665822849798270,271179793743935201530920368754601496704,147387617409,42269670743487100654289191162679429,29856974738307892383682901658996870,146314006666,139865002123,149533528208,18174821778778030903185250628276374,140938743959,146311647387,146312695964,281811264772426257750606996552715341982,142013272223,3644632100508856551023087980706,30506011840789780518678424959226021,3288099320137791868688260272295,3288099321908733349556975440040,1484759985806680735895459857299617038740705919328587946,3723878398533872701730916634797,1677031148742581720629928332301936687190191,3268289863133344097525284802736,47868906886961167018766050741913423851651367801015,127620898252338543690742159934210707641,28337441763843861024955,10397551317006367000822953176407099044461141174114772586687,28558900489821458316007685877665985,34388352219162156208333,310731423911032702999990478,8028965252845045479524341615520331845220307153,212692057929625910616795628322530791635,329668097554835392535778668967513034964,2206991148294064896001969964121238533673771585601999573206,3169281252668872079474821173464,1677031139817766893050037790876274155720921,25962752021863400093065534578921692,25962752094399687139706233443356893,212692057335377215059369014069516308703,3624840776063483376198047174880,265862476112590165051119559366939250914,265862232723678548598829126245079847140,34401264525765547754731697400451303,26936109646286007343011323707789544,43162096766047774152942870219264233,2308641084901010426155525582032168899842282,244597423605431251298635693903765213419,2341300877964058310528334680080217579884780,220668398865760987745790957904384790766,43242750948432238402841872903016688,271180037251692689122488069898568995058,271179793743935201531046476141237637363,30830530399284353119650688324735220,3149471794041146863022618120437,281816538773338266188432059822844940534,268524664176474252723476375736624484599,309730732342958201658389390558654697722,18957016484483744207437983623591579304519471355,3723878398533908730527130325246,265862476172014914599720371986606067967,29856945013239396743135804331036928,297767842154862020708585894520412967172,29856945013238511299349896722157829,25962722349988821341376621411569928,244597423605431250413191978365706735886,265862475835286759219624245176182509840,265862232723678548598829143839681810706,32454242362093741088905258800255253,4575694797429831507103958143256,25962752089563983969351706162401563,289791500535351403257753963260164870429,760349891013496714025773096096321950924712764856275231,4912455596463784758257670164769,2341300878207387803441047987334787848638757,25962682735907564155164629111148839,4437082994599965164110731022634,36348465030176330186136438178844972,2221506200552036980309000792616955120718125,760341120219373510069379499691123885335545539798700335,180786691213871151963536491380830638385,289791500822561956476607493682885169458,2341300881777161219535163002771723456516403,38944762046103104066176506045403445,311059879228909325849004238567654428982,34887794776707811614253449079099704,244597423605431251003163465779297947962,25962752089563983807211123655053628,904032306555553959086944797447808493758212629883982143,4952060006904763897976056320320,41657524977320113908159717963498964063937754140997,42594189297145527381072347183255879,281815565128544398711162796566763540809,35374632025900666463176820036079947,1436882652777240755006518861403308739207581226020245838,2177945404801393765991652593900755492540754,249914984625687903935524994637622907220,4912455596463820795857493037397,244587769029903480873579303445681705304,329669314529129430118844100839923421530,29856974723800339286011030179058011,212692057454238801643915383324452229469,370210605675735188022168430346980233566,329669314529127012267078770800868200799,44542568424457712653901311507501409,40242836246231324181125711494943075,23447356888771741744569669006987622,41945152189828673927506035142103399,220668399459952862018772237913366630761,3424329589804749168920475707445030308054542324329608958339328795054442,2733473160643470340087429075307,4555904682500627811459051950444,30830976061325863755319075577106799,30830976061325863755319076650914162,37321971173552990790660860997407091,3268289863133308068728265838964,40242687689799242288995239051301239,1137509385371621685994188157317080332076561649256305017,34400779250852148744550678072136059,364893693692595524530553202105858855293,37322020676646714446683558369595775,30830530399284353119650679734309249,2373977959347879584934389398718513078210948,3941850149484205748954369036677,3704068939758483449699226030470,1383005856507937219655295756560047774142849795557298569,265862475864968302991017218532130722187,148460835212,3486193907448872446047302979981,22392612138036380899976930207601038,1481023850745307100354381416260042962178447,1101580559825538042718301262144090851154053824177017234,92815524264693592649948533304910950019669862322583,265862475865002157194043504385235358105,25962752089563983933327306921513372,760336735714396183146175939685324353617021030931829152,1644360053834124834132871930343372253204897,180786690887057403723516010550748516770,30506011845625926320801136804270499,281815158995077412869076046160164295076,34401264537855543892709526683783591,42837340469862738669863241236418990,43486615319706200879726026239840688,370875219673627645958620333877120405939,364229079932416571308440481596694270389,366887535923986403054248095717254959542,370875219911341150672959516898095993271,44461359499843887198057040104985016,45110475893359959425771834543509946,45434994447018386152554990564086203,138791063996,138792374717,138790015422,138791981503,138792112576,138793423297,41944676733798531495709248820711874,41944914447302065171209562179834307,139867361732,139865788869,139866575302,42269195287456958222492404841288135,42269928198736575439057253054943688,145236398537,145236660682,145237971403,145238626764,359576781709455861038937973864737477069,359576781947169365753277156885713064398,146310074831,146310599120,362235237701025692784745587985298166225,140937695698,140940448211,42593713841115384949275560861864404,142013206997,142014452182,42918232394773811676058716882440663,143087669720,143085048281,143084786138,143085179355,143085441500,143085572573,143086752222,143086948831,143087014368,143087407585,43242988661935772078342186262139362,144159773155,144159969764,144159904229,144158790118,144158527975,144159707624,144160362985,147384472042,147385389547,147384996332,147386044909,147385913838,147387486703,147383816688,147387093489,148457951730,148458738163,148459786740,148457558517,367552149684165356276360816226419544566,44867007691916920606535985130705399,149531955704,149531693561,149534315002,149531300347,150607008252,150605697533,150605435390,150606221823]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1586091747258810595005038214287148293101555322680485503254557456254456396147362170807971024834970077009394738887164971487391572131511572641276280004076198548293113086296963435571622823016309898683021493388016120694036493987542854328862649160303025464982563779955394918970327761515928855721362041632145391847490223424718072314819063755973650343297506372122474281156349769748379258312560016001217996103657131523701573549869327678477509828880313072477595087564755456492117156637444327952690451630914105751071470596095175531963543993564658985491959735228355510820147441407368891799681332889805730893575867807982487707464173018616351018065175120676775040496534427807754261474248539254173517268256031518214630022654218004967268103448288037648101669754541831100708407083290871795385373131555781469242978243484440498689249739557124294284038923047338833941593480614927430017158716144884814220081013931874881870675353034247889624150352336077272037265121302667639591284350855367333642062689680036802911472191483572787191868904716501484254013349336188339732110976259066142931345229907541084624807861956309417083643414152179423153783939938236718352068959407236486110803056010710856706678311640184011481322686374874784645305133433740943269655981734600541527160164832402233407913137347081681493579495296129065207522190721209884100591837231771629789300028952622257960311391752369252653040936622829319132501723945295708064240460527835262551711204756170053634146872834133015615883881601486805128175572173927280462605340614166444314978120700521948320443134226776166319881051218421381504827013575545238351871815647642106018764150972206498053796016386070983144344584570133519811567621772424453890102587252280384000449413734731822044229150663361829011807251684725454638320154366084618435494088395317405577345297092350024382279432997502707141047098799321779499306936092687255250034430344933564521206612950216114432285728397516401242575678101235740655153539750030543648661085287077763775071140421190839340250812944273320659294933607215511095808890789560782446228063487359704572719301138026899365605113131916635388139459947528763115414428609543627235823740381074409551230579253457555519118987103007579232601616035120343230207276233620077988064999042572139014105653812451807570707995769017648425273414236451858807103819044645461174011114830684551040951372299715609845459517391332253973559807848432809762855637292788900494115518490251127773076498888100195762648350782778386170258191954620775654101197251162356837610379893911424090684358151643746955937529516501685902669516507249707057842265835685007934781589680063115728949906901018667396109143491387120608885347717939703911175661498464911447321552529587260216229464389566602296214190722789823973820129371134083726293203416888232149060725342252828495316010657543244324590210811622156109391234616165118767833310437266029243511988077522578626458624133261885052943847467187451484981872328710695511017801343687154985565046897018617355169810085533342401019649323134711029620919712357943335245591648092839127105971656536155695335065332232359695333566024451588709165844536681307075545644192927812928441627767373154066910945529646690749681299397790186343058475620492998877778751783774898175857110901017359759667382389478787498903265197017194691647809805139867574069333935272602370703232274509300245845301998597819028488238917432138390800968159067680442235759965460577849036810368449160844960891356585924954490340236331269643082300500091849325167271403589099227319719717920766089764202121506243128227824624097210819040203528049920755781692911575217978154645189237556172443245863294117886943368563501368397940768351333979493198893660849904378994883719307277534563848612626395771955031147387400892116631115650698815916879852139806958844395997326117640976944761095531748544550673129212631037793122757912262798061009965238718350940301583867794812819386696141466317709024329309569795517792359731058459234336033444796571991262041328263819184905546589625741231528191934714827829583357875785487829565373431266921160142)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [150605369858,372869061667305019767976044467540922883,372869061905018524482315227488516510212,42188739131948003989034980151104005,42837994143311386508185462827782662,43243642335384419916664407853502983,43162037289307330768059620097659400,8762595218031459531729805416698377,8762595218031459531729811590746634,42269611266746657269405941041074699,43567685481380364176538565123379724,168822178868777292876783065939612930573,43163225779453746131677400647471630,42270799756893072633023721590886927,168830454270226657116809349881002070544,44217594224227918884573400583508497,44542112777886345611356556604084754,44866631331544772338139712624661011,45191149885203199064922868645237268,45515668438861625791706024665813525,148889438561396113901364264429764612630,168827858498169851994921370342022844951,167498630502384936122017563281205629464,43893095480028267547037878207058457,45515688248320401180953658309939738,168829805847190799716883839808651006491,43812342201985809133755960339599900,168831103921424778598484417481879261726,45435014256477161523720047385776671,25963197756440607443559670334100000,40242836246231619887554211526119969,32778889669979767178158737272541730,26936753373896771997326899487871523,37159692081219635016118158491750948,2537314159353602726922057232732438301053477,3644646608061341711345616720422,4555910727129671834804542804519,32291636424574613711617968346075688,3169281252668908119266956415529,3169281252668872081673844429354,2614616411533125878225601434155,2614616411533125862831633338924,2852329912262680086762054226477,4437086614293784211702045217326,4437010451524426632295009489455,4437086614293820249297304687152,30830500683885788332523516058833457,3486193907448908483642562449970,3723878398533908730527935631924,3723878398533872701730916667957,3723878398533908756916214698550,5070913132336810622118589895223,5070913132336882697309108834872,5070913132336882697309109883449,4952064843050818288247934423610,3723869935610413541557664485947,3763492480381300689683561189948,3486156430305742534773857849918,3486193907448908483642564022847,3486193907448908474844321944128,3644650234838872628229737812545,3486193907448908483640414966338,2674044787859293621126533812804,4753961791930654664802058637893,4753999269073784576075503768134,4912455596463784758257938600519,3941811461496542637806823084616,3941850147122770305940413682249,3307889435804919377075756274250,3406927058127680724413459468875,4991683760158784831759117455948,4991683760158820860556136419917,4952064842608042356492755145294,3723878398533908756920509665871,4714380351965818014969986159184,5031297842006212819711761977937,3446541139975180761164048896594,4991675297235325671585865273939,4991683760158820886948710453844,3565412399737351657696087249493,4575694797429831507103957062230,4575714142308998702820923478615,3288099321908733349558586053209,4555904681762703998716461060700,4555904683533645479585176228445,4753999269073820613670764810846,4575714142308998702820921643615,4575714142308998702819847901792,4753999269073820613668615754338,4912455596463820795851050586723,4912437462133768681051288769124,4892646137688395506226247963237,4833217762395335503453115126374,3446574990340905884941785371239,4714380351523042100809141457512,3090043417567351111140193866345,4437086614293820240499064181354,4437086614293820249297305211499,4437086614293820249295157203564,3169281252668908119269104423533,3644650234838908665829293298286,3644650234838908665829292249711,4555904683533591429792578015857,4555904683533645479586786841202,4496476307207549781085215986292,4476666848432160535651939324534,3723878398533854687332139700855,3486193907448908468247252177528,25962603507745050016945417319617145,40242687689799242252902669551702650,26936159182022499016046890506031739,281816538773338265745710202053815702140,29856974723800339592255804840252029,36348613544294680262278551577203326,29856974723799454148540266781774463,265862394982951749853871815225852301952,25962722369331634563314672255537793,4555904684271605314527447880322,40242836246231324739633639013782147,34401264525766285732600836907078276,40891873368057206489992155247579782,244597423605431251003163463579737821832,92815524346369336322367099836121172859620509553289,980096303299369373084565040304934219289226,760336735714396183146176058533612754111600567121285771,181245115454917082018488752111769658049384592708236,1269232338501753784280145374108639786889889920920588941,168823957093254055133703095283208956804547094123150,175400714450346771851381695739424308123924785664655,265862475865004575045682733644121641617,22392701337419202919728546404504212,281815240302981611722361493741374804629,38944454997077481061004461380473494,38944771949623418457329287430148760,2308633109533045621389528261846635585475225,1484759985137642026444994002446335716239624950720500380,281815158995077412869040008558193939103,220660853759855111717377115745044271776,30506011845625926320801142173078177,244588336937369961579110928389862036132,163707095676245912167820605346989001079831575925421,36347989610424589072672802137445038,252563705030931376126233574522846286512,2945652996332086832664116297946428484817587,7293363318422524365229312173219874303501574925255145066969690182783671,2983764622806425916698300376969265524183737,157130338340923956260304210153492876997173915685563,29856974723800339718400574065513149,30506011840787713996911619969028798,28558900489820572638091760171455167,2308629782568823610469485178274284269998784,37321812696675042520708286523019970,303081428020921273522829946884962128579,36997413005813602061590891610772165,30830530399283615249872336041448135,38944454997077923800876628919194312,37321812696675042628810070742700746,96427563187681249660379117067344543429179911622976408907059919,3479275619725248328983523385117586881175982802,244591987919657472651178308204752179923,51026217449393122343439461812850052536437865484622402248708820,18912333322331181515754800965945748105815397079,4753999269073712500876392698587,36348613544293942248382821322199773,2308601204166914234778217746422488242590430,163707095806914341065460975316924850280854010991329,36348613544294680244246560344675042,19983809010724697684683687476414479662195315429,36348613544294975356125141701792487,30506011845625926573037897893188328,24442999813296436505318398341138542799347356393,40242836246231324721562065900442348,25962752094399687247816819930993389,2989209139297966947522438753201266093921006,2983764625646537728249396515536126483567344,30506011840787713978897221459546865,1677031144686099795064038543006562897466099,3288235946907562943266064569076,25962752094399687139712835882324725,2341280274929994897358997897899396608463606,3644650234838800511252675728121,26773880095735248403402004212552443,92815524264696251105940103136656757633790423012093,28558900489821163060016115469488895,281815159004980933183323050757386932992,8141604095638547892120304075643675190909192072249525736198,3211666673355196804509224523548354820213674760,5620408538847735341439116704470729969573630730,2068999877609126981555367684919829447742219,61873882743110768079272927116355900239228074247995471080002317,3486193907448872443848279724815,40891873368057206489985562741314320,2373973971095440015683280530711015258198801,26286993318060046824709804441834260,265862475865002155865607695309296112405,36997412994932088985341109347816215,3288099320875715681430851162904,43486476661956663344217073532375833,32453885830526723783090145503744795,281816538684205374434173162794622653213,37159860451945310204367207345001247,3010987210212751952273990880151396398600993,3005542694857550762757587873009091034944293,92815613478567410360157761855444102863691320333095,2308629786381926529147720057935600102413096,281815159004974888111430989679873495849,38944732330706457938591391767597866,303084186616800300898129499820508058411,372204042546194121397460360335843201837,4991680133381362016668612301618,265862476172013705378482625205320028979,751327671079381300143742187551609514912241527158018871,29856974723799896564089489206973241,281815159173344405303593612030386639674,303082807254484882779267842521732223804,303082807254493345407687254275701084989,40891873368057206490011954241606463,269408099156990343750078204944663368059641247310123840,5268825141150053860269454463809,7405832655303098032860191660972618321080153553078332101442,7405832655303098032860191661111268814701209764465127920451,4575714142308980684023291908933,47489730822237565450709589855320293242477733425583309436134607643176473420,37321971167507623768772758745551693,168821191800840131848027118312841203506587338117968,51026217428439573146002507843933633392223205423828733330920273,29856826164950110498593756398719827,16414829489969283978913743081716961676645405525,903473603666621248640077802340663536613577856443545532011617981270,4068883403585121320976726667050772104547174250616021694910302640750202001602909016,36348613616830967308897256181633882,36348613616830967416983647238525788,30506011845625926573037906215736158,24487601273116629221458566622823972569463329631,38944762046103104048166506657518433,29856905399157254167244872430818146,212690516020829156466243086382749717347,30506011840787713978897221459612516,37484250253796350409202527539336037,28558900518836120564490371102413670,28558900489820572764194761377583975,45191318289781158529746954191278953,6228786307182565075845311304769719412675682133601303860075,4555925234239507208155616023405,3723878398533350242383841366895,30830530399284353209722672281719664,1341088528850454624851922871694451445262287181683364723,41216391921714895220887385137386357,25962752021863252519134941309997943,134470283546630348015702813886870229444198434116475,1677031148742631301095789977472634523882365,36348613544294532688325962169226111,19983776343620637429534239497645663155725276035,29856974723799896564157659196330885,34401432955729326045929113350574983,36348613611995263976402144514282379,22068687851214777970012093631697804,5716005690453829319751669583890992020991286702870328944601574228398990,40242836246230734317731287641002896,88431287059663199561875624992787363496949429113745,30830530399283615249898732911465362,30830530399283615051696364278158227,40242836246231324307301269463536532,40242806545342526317200218160272278,40242806545342526317202417183527832,11330096293040006539402480719477573655202960281,38944762012252443247225932884710298,40242836246231324307288075592307611,200727545039799746109219751006428500893,6228714461587345058408055189233875411979739081919084565409,265862476172014912385984982352971142051,156864157617870762744337563727712850852,44866938387828230500183356050052005,2989209138729811890613515496896480644371367,28558870798603771284565122683507624,99062617001,446096283949101959950209964,271182714529760371142984030935738749870,353583896776798888393265819896591225776,11683460271360928952060639893885875,52093929536524157817783,359588708360514027078129786800073282488,138253991962742876746046859520825103290,760346967697946270602603762683033794519740114804872123,2337505251030925999026462626750,3486175773561578226605655364545,3054543355125911756185756192463824430764995,289791500535351403848500148974770361285,4282233123276535247531950838859133605558686662,289791500574969112473386983034631885768,289791500535351403996074101564446774218,180791640716103037802978328794078909388,281816538773338266188432064228407645133,180786690877151461277913056608269046735,269408099157023010857464874322448136472502234062623697,3644641772358171363418626855891,2308629782487614741473922008970908514128853,25962128096455789640779783964758999,285803329829580036330057194135986017241,303083537579696609788990885333387449306,36347989618887069809970807240135644,121319087369427989526499044688662689905019254313950,40242836260739172444772137492321247,3054543353746787132508587269448883001824225,35537218114064400044272287634527203,36348583901434321181318742463747045,29856945013239396436858044321010662,903467175914444207197719948395321290676316356553928366096687305704,204715715923878005484186006542571312105,303083537411327093925120062428417364972,200727545634048443732645679314963469294,36348613544293647100473241506714607,993845963730354090201080174089524756296421469681980400,265862394982954168886535065768265520113,12163225700840232273124575825084766439910154088252062307321,303083537579696611560004540344373089274,40242687689799242252957645939315708,281815159173355285635898075109173498878,281815159094115033863437595624881787903]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 67064572182076438604018865078358401447688510840096480576008356321759745510445801056197776817759468110539793766391846841901520596658764437486384383854048761774487889736999204484734402815559747465627606532092846600826293092419170285461954720981791369095313501150073399922832141850592334248645006797498574130943338057207505311815390320204626543882203509385588364189300638524989302382771462515270383637099113242521694233185974388704309773155564666409804412104431333846071810189074353507237784320651838137686411892513639042447505639106702471674115989953498844231375281845122465332057817674232974246100553405138597438911145241291432569789949740928461141073419384408084408392229929593794438261978835889871556809147119109367272039786392935401657400712551122316610756560253123826043244838953039703515948228179148059996432157014643288026467785063733609574837321212724367817368668099269878193001731008102187329118456912355708470616626207868234075442164541942775536981199990258943272920990501450245912735975922047900211579318688233504094176538887331733494356195016497749133659139934559576952134502068846153025669600233785427154173361575473563188208767698030175480916930700999551920833619632692748181630758041847616664112567919056229220823833776256875157736885112755117127165057359859287182005061877103196687850306285479541331112758337062535782001391949089221426796245986337259340926123886580630539611686812991570697660994446382118027315970688148088204548662586003000237131941024336319643649584436179464543174999502060718081510781074283926579858316836517863314953713819603353217981612814079396574432648158840526777590554604858890356072928718106914251489614909393674932726570313859555822248082553963514611738947686273212882263935838783621252825691904572217937068693413499136184328954828800885691708056622371126409857627315407960480819747946483631645409522028773701659987084154019997804770046428487526955311196575000754998372600265081464179158958808085867978951948457987008958967138576375443642404016369468689885657301069243060594336358661954003641465581375877791214275362933047605345792821788631002017816422075510908014078598552769116813212821743811292255998113648655525261866377022951981282728660952059578285592021021029129523737142510031182686169749411227962884733419018973765796096822622553802635734406785629582111288588345485555373326784293271255472279646835614416954364513544143203029747770447829582093990619848586528320133166712713354587500969293408667585081753538680347283973222981395710238896374548964330835294270322647655803957160042180626602714825375135045275717752208245636196128820075922059173260813622219614930436736172563658783038071984049126305779597629654323410570243478600128936424794344381920608006224533375837133753846898493252352298120605654459347810588688595526441541994316994712180980955832032771739762639020189658766070438575051280879879457033660728502297173552549000902555734218037474369278758203791547631480046516002840820033890685451867186502495977863947511515117517720508781329323529190372427595371278753078109067093373483720839924018070568880116316113677052265813539370005467704527962434338781016877990486478925278774987816146552669061674404856611389590689952480383479409073477896936728099355038245241389403782766864694014437616584076075375520263083725568710010526151885974276195224841781174570547373123743493037310201477253265767104860932433333651016183908608304267546336568444542852152808273682578640003787364422333412563281564353809414520528981272252568593690311613527109431930149273016529414064072149120892913617033457237638213257908302892322832948251112483816527895616255804834085517971220684993348579779824168616154296650064619439319138780670623737585461663027478575350662334403468219525597119906924011237114788625509756486918484282419879423818048571899682952005942538986147733341843466282255578818670768740902685514300404352671931091748014752342646352089491793592391655865731645172507407012184467635029419898458860001287027513468534096991592601468533160577768173657165499652212617153613852896155359907933793717227151183315212847929382726014283933407111504517844539755662982512688769493141487883095135422537290404824765578457945903424137405919221414762823594952365133322691718723831299884921789098)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [281815889340088927395115333149443494917,383589347558313414523857247619236953144710258435346368362185306039163211224074,30506011845625926320801133582128142,29856974738307892383735677410907152,22068687852419423748623281525494802,281816538773349146078086733716388058131,34400957516636542958292661924271124,329668746621658110463587248389175546903,2308629782974481707271758689410057663419418,134472423808343525672186717381100637300792832267293,92814810542832622876906183526533030314785837618207,33103021951285464729818228757009449,30830530399283615249872344632398893,3723869935610413561348873786419,212690515951494842859704873955001111604,329669314529122173022133540928552866869,353584464694173729691511836379152716855,3763488853013491957046961411128,11240925983341441521007394059237973753093755966,281816538377193826839723596556755276868,30506011845625926320798934558872645,3644650234838872628229469377607,252563705030939839788697532302248219721,25962752089563983933305310782461002,35375028196935940409237765856302158,25962682755250377395114879172908113,40242836246231619959664587495085138,37321961263987309521768161523143764,309730732342969082876227689542533977176,697754600885477211883748728502318361967122274891102690549785203802,4991680133381109777697224823902,36348613611995264102518327780742239,4437086614293820233901189403744,180789044280397931634582743388680098914,85508105368150102447628187303475393256966192436324,40891804034951787901624815785350245,249905248999747460172139049569671025766,22124680539817591831485038769703506774580434025,25962752079892577412450068075025514,4555904683533627465186666746988,271182714549567412066571908728794911854,3054543353178632075598483421523380140971120,303082807254493345260005092149665469558,4437082995780556760633517315192,348267877318712142683245419468543038586,2983764622806425916699480968589982935487612,37322020685109933053746711951348865,2308629782568744379888528384419723834823812,30506011840789337598627078824825992,212690515951494842859830994535776785545,51026487198542791141874726225649425525028707017680995911308426,281816538684202956582497904731738084491,200727545634117359588183657859957331084,34401264526974473574346300804338831,29856826160113374148393130110915729,28558900489821015504066916299674771,28558593473437275036170014327575701,34401432955729326045929121403638936,521084514452082658616743071,162184233775764140360870569237741704357,25962752021862366931282220647486631,2308629783948037364619671061099467362276520,4437082995780556760637812774058,271179956003212031039719917882912281773,271180037271499730046202059476307809454,28558900489820572638091759902823599,2308629782568754283408842757536114598483121,36347989616469661018706706166715570,36347989616469513300632327317918900,29857420400348812579478538015904949,28315135193648142646317009315632310,29858074087093430806254038289913015,22068687851210498055109441380160699,303082807254490927555939795688977863869,181246186805370930926867942350519935138283427992769,40891873363218994166107038874834114,38944762012252443193167342312887491,281815159173355286373839906644562285764,40891804034951640327678826399929544,2308635765474018396741099128231238623827145,329669314529122173021809283954405446858,2983764625646537718577989958619093085918412,40242806535669791036232736749163725,36348613544294975410161736666748111,4437086614293820249295156974801,92814542933886252825460944645216400648388741108946,180786691213873569667601768049503638740,210880473965687497294358623074224994536311906998810598333263398044356771987781687035827420,281812643986184034713948628240204829917,38944762012252295673268945161786593,92814542961122135432689149566101228236348061586659,281815158975264327168581900466495165669,3169272790188170816862733472999,289792230989302851790598324310127547624,28558900489821015504082323689706730,40242687687381390667784777257948395,281811021314183953288591506791925552368,281811021314183953288591506789509633265,34401264523347253393620483181909235,40242836246231324739686415571916023,271180036964461581656322212317681587449,329669314529129429085700331937922979066,271180767418438420582623331999615292667,3644646608061341673967591003388,13738239170499229752547090527140335941158606077,4282249478101933452294198662470003727112934654,2308629783948027463517798767140080752792832,200237054279921088218545874385005238688609055216898,271180036964489387983389212711083316483,24907928122761270771390344061850884,30506011840787713996911622384948485,10691910169163352806344408622477431478374183553507003208967,4912451970867007538901256017163,30830530399281401352353118770599181,281816538377193826396929646011731940622,4912447133983083493446827644176,271182714549567412066698020513477563666,11770703287353832675223974678889524558792222358777036707096,265862394705648344612942549387177366812,281815158995077412426246040418568639773,2373934754001736534557918603079115039446302,265862475835275876673440246468148991264,33103002145452433817909320525550882,271180036974392908297564157524103140643,271180036954558061341822885191557485862,271179956003212031039557772898600752424,244591987919657471765212120125478966571,4912451970867007552095396336942,3723874771756197643273661879601,5620277838513471104152997434859958932336874807,281815159173344404860799685675424421177,4753999269073820598275452966203,3486193907448872446047034545469,30505982130228837633523022038734142,180786691055414826935007816193742738751,37321971167507623768772767603922244,36348613616830967290882857672152390,122688148807,26936109651121710621469832621757770,271182714648602611815201425556213863755,2177924133907869592566920800272141586535756,303084186616814807565170953410467599694,36997412994931793837440328041502032,22068687892318255800852101250422097,4753995645838190642141626111314,305743048296170241419773709269246285139,4536115777825355249546074101076,54455112777958980425045,19148456740462739592814643741037911,1426203646406363384273394832728,21905774902143333542429148926023001,32291636405231357677767748917237082,203386325559850936588295129537867519323,36835133924361464179372770690438492,36672854840491327065965033857062237,4912437462133696564074226685280,3288105366537777359709937374561,3169277632975053047279622985058,3644650234838854561045811729765,3644646608061449760358647895398,4437010451524300507314308257127,4437086614293658086721343985000,3644646608061449813135206028650,3644650234838854558846250685804,4437082994599965161911707768173,29856974723800044120025480812860783,3723874771756197649870732563824,32453915507237153225034192329905521,5268813058533514346204580943218,5546266388730122256313482351987,5278687557543279717963870377332,5229169955971864506967905408373,5397655544949697129464526443894,5556111869978225804651614344567,5516497788721093635854842369400,5149915193842761513585971795321,36348613544293942230364024766207354,5159874335076400882013458011515,5556114288125048972284382123389,5476883707463961467058070394239,4991680133381109799695511459202,92815791955315706860669404624393701683093110199683,281815159094115033715935707226313069956,281815159173355285193176217340144260485,36997502125405991713046903845557638,34400779244806634040597222914266503,37322139526144040796913117822326152,4991683760158784763576779052425,34401432943640363051731204000978314,4912447133983047440458673821067,34400957528725801118401359754040716,29856905399157844589160423312758157,281816538684205374286563181407927276942,18174980293139174060225129935279503,265862475855098636879760462186579236240,20446610168748161147707222080230801,20608176141121031749943739532055954,19983776343617473274591194992452153018038883731,20609107159080908168564921851647380,20608869445577374511098800090584469,19983776327666737325172204517606521071232882070,92815613549351460159653088423135823519259230672279,92815524346369336646885653494547899642776530130329,265862476172011286936547585587996530074,204715715923878000761675388690687989147,22124647882680307497095562130999490004940756380,22068687872975737888951016173573533,16414829489969284127477428128339126327112668575,163707095806940261822744487546271175602610239706528,760349891013496713360023352633017666443799748428109217,760341120799236457325202049467025807126419798990198178,163707095806951563424863613256323665909027014186403,13756440327261171769061206402216927715611062582588363511205,168093117077052328071880808247320090990790454646182,16414992826172372935346372078371774988754130343,20608393199860114152063366123438593359930070440,993848156205877428237179536917616913653569662451258794,110282352043636777697210329028694106458775742870877256352535979,32886730854124797821054468377034102546341315057068,923179082629305999659778346692471475205509451836055863107735786925,1269244030291975666557491664586777901715683176440403374,112692759038186976157081186305158818958779754252025966721766831,21411220025677096173264367155691443862783792560,904032306555553959089378864881746533872071292051985842,904032306555553959089378864863612351303845885512193459,87588128273402520507124119655136813270384987553759181552391604,528338069369770433664980406,513830959534394883568506295,26773830569670458128924066040616376,26773830569670458164952863059580345,8762595218031459423623622881809850,8762981469831269181649889574098363,44866938387828230500183354170774972,3644641772358171295239509677501,42269294315407874408901713030387134,92815479565184591517281081218564996440693279757760,22124647872710854139794658189995464314997446081,10794834846150292915268020629002363706244437442,1436882662589568637706964861968268543740960822934279619,60628364233209067641020932048097003699985921436651303511730186535648368068,41965017434389698994899431035885241410077246356043609283158967218520298949,24130789349940707525152389174772246711956870598,28558900509164714061631926932870599,43893095500582367861899587016168904,44542112798440445962242664922518985,26773880087272767395863820668868045,388070205934956382462776784,265865153430275555696502343447651554770,29856905399157844589200000361731541,30506011840789337598651277476894167,7293363318422524386185053756944507109787541871741324338876749714822619,5031294213900246060768500815325,60628364233210875446320723412156988407339805244579140990098192177588082142,271180036964489387983281088936362644959,44542201954304300019425623144568288,307104498373771494882153953,281815159450642974103518793608595772898,7563155343275210336960400138174705560719339478105752568430929575679459,3495972896744041673226151106020,40242836246231324613532849448195558,197679426283923579213880692485105255692596450104807,307102727558389216710104552,180786691213895330479694563797010486761,271180036964461581656322210144965105131,303084186547469613035870263197219165677,2308595886605814757216916190020372488525294,25962682755250377395092883033855471,303082807244580152652856726250561213936,307098004867506436405859825,289786876145961771415217476801295685106,94768240115,303083537579692983601881912592283473396,307098595055344753263908341,244591987919657471765518364900140160502,24130789353927823238558415041173656935711315447,39593719909542588444285720059876856,307092691088311704374089209,40242806545342526425350395924059642,307098594983146421737625083,271179956122054274810954279288916678141,187094868518552987273911242206696292330625631655422,36348613616830967110730074605262335]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6227630547846656102725459885255252699564698707798052253489472748467395548686746263692979252413694452184472486606794157619279053901837723733807423824546744222577641993457969213495542418466707590941651723609689880928128765566542742746886202879576260754917524345478693867697510271076388055033744831068261367764883074026774516402716770015273291446892382330150177495453422204950213204994125381592220618486820227399360220056389864611383539737774395647375809013467916478448389005864358797815509648021999874506285206622948255773515544182444754171996391381180325540081988961666104470486723327164788149300791880959080161106593303710256039583303169551133035231232089584544277320641789385100955589107420423114761041577825245296910629440944479028391544391992158263511387289060968376777270525233573410860367628056365288187538855143304288480969855698146087068438367434047044632544325465687719329825910475244711485568655131527584269848606355851423972735388304212868424337509516212387409305482738406251659877937128346966644397870050671300592310966556196234209480777919264160677623287800978342761369096660377699544105342779454838480118452454740072237533025990931717118674173836914993336087097468340411103376045895522210068914150428386321861047417981100458678511389936082089157716790758470645678270818080440223060455289617197209013467115011065751958225798270965297203230535631932228770795654765209686557694666439600248564033725528561476782640662678430415425039603593252531879402900230939924675215744692807970068880221717582481373398724008625444476160116474412046927315099716730199852435376765578441239058323701405808730246557774298981105914223752808218333005971781676324383463064791525479431629686058174496640075092082806755877967027009498993669387176193417406700978286635928810352890124026367198612428693716385338189788760049953312928888400046522469961516593688624166647740536978952223975590355885572818286227903140770357086767254748987985906382149595916760664559101565288695741680001674733877166369584465124104225838544105718236219306890433044276032828480952874277600410262042884829257986789554890368668494117692258045954720391518776860226834370383627059434589677409125703885630094529807732344432468000192417297291488067630438838767487095796968307098649480591479443580774480373605682100868039686755444824611918517227607627000422368915225622331154185987475334741196995925639029041608707634116472810579332927984230747616290696897618640369134626509865595644661790004701611050947899490999171406416389146096886299016097404888116095601270595887431860126966432412508089967751569613699508519963144731885850971673300650652258534511769188751301734734271587678038284659880680645076682729297301567220602882369840711048260591471018938174882356657472807232743499036553702506283913088155446751673075061785036851024923274928591811599333333818238531320339719682249553343522410745519041973805895769874225329225802309953975224087696802567893651954566225181914659223167775092759678654001959007943054170898468534343108487840700105763065390400370843916433898648076863651149962336915958755312639623775217701510622272169446361362138090817094490082762611154357530928259404764536956247000902060991134044621660433418469963098552825578603901184473851618168809417562822927502855392795550917330677837092051586855419643636847533906041836767881987604564570735558346722768408615644355380735579757915302424662311999352127458673419415032779397675987032723456738860470588276467168162670721097564305316329221234826365591606261617272192432955527093392049639352898654071878854178987214180799012458208802530458280610157828067639536982332430589440155383704605104498361041938080536920810029070382928313602195773911283516250864614888041148314318146802488171584759194172437144344802154473824894213452273292437409260800416673136656625089213664373031859826468759874013052252561518575362007712540241888908044404335813109193147238957178886644406898762574224572213893885919484599918892927251244246286633798091591790135388006381880075208052072270539475192597465346808419654456643668024006541830201225113155646718683549156002186966275700141331654993000409090703194343599225933942829516528137968320048280078476578386606957991651472512120213197305033262552)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36348583891762914426227926929806848,2896563935017990779398043879188531699062273,307098004867629581708170754,307102727270154442511881732,307099775971259828217976326,307104498373784689021687303,307100366302975838640281096,307099775863050291858773513,307104498373648349579843082,307104498445846681106126347,307100366303098983942592012,307100366086776668247430669,307102727774482833986688526,307104498661913910103643663,307102727270018103070037520,307102727270141248372348433,307100366086899813549741586,307098004759420045348967955,307098004759534394558256660,307099480607159876518811159,307101841790401311341418009,4714380351523042100796253967898,35421459800942293980699,307092691016236518150116892,307092691304484486487873053,307102137334557287205180960,307102137442643678262072865,36672854840491326993900825030858274,307096824095715345620669987,307100956238586188086515236,329669152269852600904850143745189221925,17841979199965359313391569678112362259917837863,17841979199965359313391570858866112563914479144,2177975979803427210865569337747048438961705,2613538739745701888620248441083411248322090,2700649695394632506617550450498360368829996,2613538739745701888620100975307372582278707,319035328422428814844518722590063597108,20339662694106804660031618323319847569590588981,2177975976558241685163848217865582537086518,3005542694857550739783865175578043629311543,2700649695394632506616665006782822310352441,168831104307700759727837183830066075194,20339662688789892706608560403651819071921722939,12132988410529487845262913324741374078703900220,92815524346369336078631532366491218702825454736958,307072276311779123620624001679806043714,20339662694106804778865399171257193786654332486,17841979226549919229089887136296611860237915719,2989209139297838215057717644996720462272073,2482868979834847229344587045245426023536202,40242766921589124758391021220959821,28558900523675365833977211120031314,303082807343622610384487175481714808404,36348613582981044305644446177334869,24989711416489013764852949767591511,281815159004974887521045105129060308569,180786691213895330036846605238414874203,1481004571746467187767210688394810408146524,36348613616830967416990247798216285,281811021304280432974074240026029594206,4437010450491282843585693619807,2700649695394573055267944451334757364930144,350923493198474048044319940170211464802,30830500683885788332490530710001251,26936278024267008336379222115620452,36997412991305459100454209546622566,24130789341299264852579153870236736965297772135,289792230989302851790598335305243825768,9809162813379557668365207738423880430771185112591521814121,30830530399284353119661683441014378,30830500683885788332508126117271148,3169272794910591327533938546286,66696020751470984332238641286424865389959195665997090630243952,13462201165874805119458173988412908959428935806035683579505,271179956122074826550266030353585804914,171007021723901699623943275811711212730661265086067,303082807224774321836418643356385810036,30830530399284353119635293014464117,2945652996169827553417051295314597008840310,40242687687381390649757184340432504,2700651025677343301479678218842227146626682,4912451969686127687807693788796,30343732754501496582094242084230781,30343732759337937730315707165120126,29856974723799896546138862640338560,29856974723800044570458016686970497,29856905399157844156814854253352580,2482868979834936375534968149858537886193285,271177440786321753299694849295800604294,4437082992238781898485578634887,92811853903771274914251383053554159160579016803340005505504906,20339662682806987432577193640063379240271484556,29856905399157844138796057965860493,25962752021863252519119547878774415,271180036964486970131641859677476361872,271180036954583449817358817478283368081,2069001871613459173593639282693170227156626,19179936792281565749173969120292328886955841171,285803329829580036330056983029484066452,3496097431895658550305350358677,32454083870705731396463146419361431,25962722369331634455210688206870168,40567315197899080623967188134008474,903473603666621248640077769668901417762768328586207504303445513883,10005340218350226004588780487884988563374706649691425871516,43243523518530599723453031593023134,17841979199965359313391569678220470654631024288,1921986594551649649267268345641602916652707,20339662682807068562215605737969866606268126886,329669152349084385622141144489129285289,20339662682807068562215605737933837809249162922,33103358707245695955364507380618923,40242766921588977184368063338157740,43243008471396465965006680765273773,40891873363220617767818100490344110,138253991913213185178547718289151760050,6228819238102832830536411898198665575206750208203872376499,3644646608061215570974169536184,168829806045311986642802978378218903225,20609265639590651898085404767033018,20609265654098647177176492921984699,20609265654097761733460954863507132,20609265654098647285262883978876605,20609265660144014235084579724990142,20609315163236851997049376003724991,20609265645636166547960479755933376,168814769186232260516968782559901693858540381673153,11770930725506500580128152530575954299558899595206905468610,168829806045304732054867622475435775683,20609434005480475819603176643237572,168832483432325647298643600667748734661,168831023108737704692656118664849135302,20609265654098499603223903245571783,1370957967805201417163056900149885376535218642663904968,168831509886574236076400662001811330761,168831104238376118413894083522633012938,175391526543324977234647383016854842881073394095819,2613538739745424582797893724418202455643853,168831104238376111624879770450149119695,168830211743020449517901954486183040728,446097317110909466358945498,1640342681017776440533565915322139293612953625637623516,168829806045311983838897879174367057630,1383053771122908542917751762244712368838368,1383053106914905528616403717160152161752803,168831104119526621087579889357268850406,24086187878816397304644854518898298580720031464,10741033854918517768612084730862527613207647232101650667245,87990549363443588043315068865755395761305804791446375331436274,51026217428439573146002503855925077927526420495823320274835187,24989711411647997950219589423765238,92815345798829678213509836308201857328358061643513,2515536087546094590372887607136021404587770,1882347576928310683787304819630770437671266612525983432189489667967471506034883285585074984700,19960139378827648578792758921860863,2357312293725581489278889858818,34400878286054996354726196572100356,11330085360132438510896070153433678777466525447,307095642855620262333781768,91601697279134055162853335837140792540273570622253302885553930,30506011845625926320794537317668620,38944762012252443229196140943808269,48598943934764988436256536125850716324280745957134,2308629782568823608051042648757317378774807,2308629783948037376709519607059730924836632,15543233663905712123115617220983663719198259685551404698330981592877725092132976596766,1383058424394796122671637311369066266924832,1393965405687933247717782063706294398097186,750401104110672161819626969518511458005340146265139230592206116646,110282352043642258952896426001575393310186820512911999942006588,281815159430835933474880638420690147134,18824324472458768444223765541558079,168830211743020448927462028939401533249,112692759110034763183430806311465660124659391993908083299718981,303082807224773112025065313769204488007,1882544194381566052041068097968746529155351919469771518971182127625008501555074893,20339662688789892676883487628907078829262247758,92815479565184591517310791779507845567290858739535,44715231907040337172314,2700651025677343301483367621761737236551515,2991094064390740015298436863838,16414829489969284058152785928357830932761712479,92815613549351460159653094471306768512151376041824,3733735970368301969457898133346,168829156215831155805727893340061210468,2989209139297966947523619344821983505225574,60630440157329960855212733810589108642651999287201582847604499658360756073,11770332094437054147868456017805518726433886655574164543342,1511636269854117933027491135233526426403322804398462841,890309567208102489790608136256566625997049708199673379886234605434,29938936276057447151195980998285181,34482612083940947891217815843051404,127330170315526918506859978690304954624180186023679099196773511711419729568290656224548795,127330170315526918506846498716971134093020404182219492168034134337622947450010371715799016,319035490691580148381606974190956976105,16020945858162050414479070330541566302091495159839890005980187393941569027628039520526083180500990,12359385130071378301009288775671295246918253792247160248319]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 845710742433896844486118892930821467388096839796312540921348485898168945450963937614733497508703243290542412384656494225163022737351846794365900996901881626059857359920467498719724997057678507412745297590172821994476402138686842608677683928047662976560555709691626023932163594067707832093496855036731561676174805769829379990648376725139837961858090604878057419154649035698033566443506825782953452113100276619045626696160443698368905642852027901236509382906647327519894100378475246855761363791051704812655818625569711505767057306421899849736321429253046035322283345820874376562295173631317521919176842946850556179479785656271267246743811854105314402820253144677947415306150380679108345432466816668313208158865265329825928196627369358155913333163075819737329960891706511193467144556239201514999458100362139334512995250170955885774530251229683646805759033665863640467244711069281197851156624139428122221203862165354320717627927799542609079335413053007598871652706316921767632548941176670886664066718895908145355338585791373939331433502783231409715375978248345230710278046285700601169362983904914276856781365739417725923528202604733597801193070286242293492607302430377097602407183411484760955202908348713178813591240582871052489973320154652721306266060134590190106981129961881681902543315103712845711581296764067505385862820463370895808574345196505839569529914423413488345914145261908577732598107672451369569778919678827307045593184866470076175488749683382232507548194814912935714132874474810129658466241241683064524744338310280967099627402473927233948473058152448276260105894705150610922569722170404716367080105374689586198653314263720781714037395249440644812447685285785471764867044046365157226823369978294280845909837771577044912197169950453905010803654355939103549514737519049361185629561612953188860174918534130681586911863210630492999331839055653887493350563527749704828334015346141447558803397362965334705988822058503355119975633094549938098388790990727036138968317512459673440804230686515956986426256834776497017696773189531870371113748752741553116631509909332032445550685564131236229041934282868091897288261984347688980729150980308841142415456101373760284657399520628992235976586669223146941892565491146925628811301568052906827733177741512052295454435551608032054558885029963986224750698411472345972961591803027226185923278922427975738870724858898477542657941130560996583795719513800414484093469188857420054883793549695872183141480203419471440923023991386500740825530088074045740432015488966141934519428455465782558420007144467460107046365353053080173729750523176450899898348938810991461761169731737666279492943836947708263382433899358416031660417315828488359940625719023828434096896337295301704590737780031941173408124961065131985719101289958486980999976826174500382098131472183586160558975655068218450420730562595058217940852317645491860642941459660602812705703671724363809308905002928886530296685410162078769192713761293744754067752333663613764644116719371198798673390800236793436535349726521656256979313023622598607197842698331402655786660906730702320179227073289054219821064107430292784928480816059891722170131986499317828393091742676285022100132516120365798544689448460325157750784706910251518309514229142711368328492117069152970401612396409338444948204985828951844660375836873023471653070938790145038305208547352858953583957751358550474660338535047354590462721284294881260803389682028665411805628463850279639789469579124740504294375543520273751687074848435058907625000333456216048594633017418320614962358622083316022130711988630627009958021474336977255015968666765095114995685692081018029084107973664441891114331972234198254725745221528581306475631611798630168616729775036809686251552305162677104936815332082030733969588246790019400391608445366827798639329794909134691712631668)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [281812644075325389539402783025867790354,1341088528181432290164463485619342444625044784584857620,38944454997077333360948881503819814,29141915913105864749929985500140378352663991944651350717135189766197707698139555960900,36347989615260735199092076455139399,28051663096378989272845077969085408524694443267121239816031386197367888053,40891873363218994148061854039775500,6228786307182475872860529498309605562812446198974778382606,40891804034950016671893775145670927,18824324433768419273541641257097490,45600675622578395650326,2308629783948037367038113050142697527187735,1383057094192898005207434021762363069700377,44461577443790872061713877715687706,281815159173334733749390673818695244060,244595152748048361155839798322220505373,2515536087546124300933830456262618983569694,303081509101040876746742897576557943071,134831242885678234715287371766528706132179909974309,37970849813664483375029323817425191,1341088526040299386332480029373716878818225209568663848,163707095507465858256234090525961858784857899145549,271180037053621070811828468729099590028,8478221253777267287620030951121044122217857277613969601544166151033610206399429691428690085386637,2983764625646537625490406682335682154568078,903467175914444204639646024604133438895344885461103893394369026448,36347989616469513300632329734068626,1034939117892495671949685230871045550216645663978685998134564123085479706747698363922741565843,12163225700840544483585937144381714395999400986199918385559,20339662682807068562215608246727060630767147418,27200551473045365358018376339323972391253810955682228239319496247191097776306360949166,40242806535670381890522439967316399,168165516615469024645467097897320978865,20339662682806825173300366788189473871744997810,166622516702999359405254606136240608762733174987188,1643335103256201796808859129444935175675504619952675256,107677697782156332955455546982673157297491663838976164132886970,30831451430300949431451824498284988,94016567038397921301390417444556624272689788013904826759289277,11329900246524833540205588091759230184787057088,168828669438000666394515975002011507138,112697712201474087053941991988426826504496253620646727108532675,7401176777017817487208585625625543550497835090106721783297815515765188,1383075038203012882594716540053124995750346,47371563053654512605643,168829805777881873995441550536489703884,1439800539904011401719032146094935061124998642252126672,20608918983734374442753815608695253,16714428880702844391774112766695895,5239117005438442422299541379544,372204448214187186445011422085890054618,1382930588950547337138630374116422007619511961722984927,2613537408164619751747531308733595598068193,29938936276057447385418354583804388,10005052861550576072360632763586792032583479489544934529510,1383075706305931883941663034369009574877673,6228819238101226817498076775971269409535033403156736088554,29856945022911246148011396324301291,170161792775660277272240863867924584940,168832158973184643259291291869543537135,1481004574261951502112378699079318522698227,1685199085051895914015898220603048354278323534860921597487499572255223,26592163001104305974301515087795654680429314200252952408128097700730685505817347299833,34401353679209778997006357381782012,10691449236759135424749572646024724539004766243684795980285,168830211624144354642117927847143545342,11330156174760486265199474139231496748039313919]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 76621391709224714834872524559655084393643402310137372517857440378908403163892583708790532905335989786965190029432431270886216515600784581155334931075111103245098690560532540405346096078631554990444425639140040897566589662286918728360274025972776344506471485772532062754941172310048569180385183686726397462008557761361711423484504014398974171313230708515598797378973960047865014018410168404781888842488391612166270700888991110380932418149895375514000016057769313343446978280911115278275547827073779770102756925740124543095216126246003830097548280316678255981368592550970631435353752419856701509167505179169204737828753138507058163064643510416237528123107428349778237483960203329190264733852125888244219021371211393318911913024996257505764890946965132253859553602081430348936104279646712456770678739918296424356572999234277168189391802304880965161682306553800416940057144523387878475181077661294953726808954870596372303582185180618939515680208544290102916762466504213980899861173386616792159704665876785110616211326022397607186136652724912609961060325197180229059081788444632441488860448967052704405996683401992365793677607957438942001024356036580726932878833390948886958132709759615242337408889565697513135738878812929146540106661459513085664978920911584590067891526306063554532491178565824700756968345161163782510199994354261094919240619895764243767549362679935257320489816641966748422147845140493521991705282039786737959987047806608138944446764100940138126384834542638393729506484367773393656236509838987769180763157075867371785512008811242852722360456810916039551621804191220234473670427211170700117112795453501312561028828021177339216307520235520257488422787082954657643176908781204429222817861611765430456026319501141286146331242848194558084551340224880060510165380885405245758586563791427444939066190017650249787867219916483757586182385095490389311605343250910224335294793490085680040267842013487100789791748250710715579270730888425119839686169623071565796392877305734203569122653165432647343062156836235425204255216203914393750914815936544888174445311479469947810276539935774562545943361321526792967842729533718879687347002203775190666322377771568452656163304264897613480082190771374991159520546700695715270911890624781430243930613961386571023104475181918944506895883909500736890637781953001757041253163202041489445826759798833846550292497066215658153197386044478022043024823318804974145535888140812034552677608427816035421185862858488707679840711468375032267849467497252112888253323749422405902580215952158842052992648229278818641614856925115938172297918583747741206073396111796498330422100805381789119441490031606212090068099076468136980330789004777226338444671136387601236937903406491025757680299403944027752426590853913906891700634247276629007687445740798271831088091827679014079064803718519839570702722564168383008837027701061152976429516084169382284478544638881629443368445065346847719871396482206335469146304747157415610940206337873304627692976174451786874429398333854156267604241060617030738856918187841942224640517932543110915588640736852)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [11330014615965239826388342536995014070739835392,114098477592,354249402923353676049542225434547624474,155295879008241008694628792068308775726702768953885,204621559322616125160517519906522700482239703423532,20339662682807068641443770760991398224311097908,33184537840285937331211439871826486,374189365104777905589210038617256006048644514963364412,903473603666621252659564122368338326072076526067352401456620902975,33103031854804450847416890883316300,126335341539640238089942643651767614172188681781631781673774243053601583271537028928477856,1747827161026359502094195381435814470261431,1104521098978861947449668380842029057175752682901150566,1104537906381506617713100182263364248012994331827313514,18418567331989838239479334831397745,92815390400322069765876035751653857533928576293750,1747827161107776361942944183428593639529335,11206367727893339629728934024782374753935365949577947913111,568963797281905065373468589426295286013709740517225738214556342101830623396651885043111795638974453750681,418006773075691281919661689025478715301753606619205603920026409882,11329900247191800456070814421798550008932899741,7400923364897180118981062899070105034226487172388799265687295145286563,4660951425692861404570644409073956234629720541502893893206673440670078165269317945602153216466681824224058310,210880473965682973392809788184799525319580920266276053684173059394078601661087810791414738,155295879008241008126780822873586231331496321620949,11330041822601829113015663287711276737028692951,4660951425692861424949956112150288190056840212242284719811613622474230142834326171117172684815293374659664865,1292693544441201888196482126518573627418761764059127683756563333516681953753860594609541352717388235541900652423768528119094909716004538723441663]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 15924640556553578176112778014798358738009475540436192458239898329840951002244438106895107437340119749777787070448699941200562735399701633146883265713899393877135385748778251452758989622553630470697499439857003847227618541858456343409082273905820280083852450406206506193187005529036602978009757585869925253147706247146661391869339689142537718621330728803448108787374387114829051504136936023994513638522513379305437973257610445423475305754868411064812414488283883254513702788040506873914707540883095000714360098067617635771763306460807099794945266289399095049453828867061850979021263116364101396743798677162107643777986885847763142627120777767284978661798151132092223628037144016841908702603688205159187850283726223994553397471636224200873490305398512973895229476363186008833047870381228523538280360836683115738456284640708112244124754627753525260825965684094764906207582500411185781071956407182085218702837206972501826602543588711926964753636371415013775577293941216099427414465542867221180336387153162463574088821727722531101974256354686421664363944206984687915182904860128313204914968697250811799617317623519584158573645386769032449400190568730572213496066062109696421899721889825372169194747826339578560514386612987232660006107726530120391698981618360634806170376922307070607251325106226884928233730575677305422483699777905179189555848674387776668311063927548492102529409142719302782308135815333379586470509542201076488476710512351601635871565403337791216494259738811540248362013385915853929110647118562115005696605599846566470772053349857782916616597673273455682782731416002856288355991632690914511883717395705153408716918347529638465734397035534746838480239789591581059904636465175023297495291168841294504348543297622871130392499654362002343877965375888540161658253840339217127262475785249843684265949892181212419010567772391448062123220952034430140984031232961941862713409302657515690315542894001898859303821611089580096329603327198473307550246378661889441122968483287459543120549124262569188572666553899840984283312541275039264326438189098136131727483771871722231048529025188267077329913221905892025277167713511960717287631018386353797887520816413894431036062153479336129149547393042131066360375416340664864910845067377424495335482522661492196955319503748514851679301385936424446836297174479588568781758379131628807267762138866673325547986820878859265553939887346120197631569553911395616644514377959952272821186555881791761661316379973445515100751292749080594953043796056938889765875958495205451215015984618905698190239223438768003072800745224613098904869274167689645720687399713263118920879936204170389364966888597199565365730435783301698859348265256620182907832851750429569132353181138883288377290828611620131348733468151210752291848154427657317541741653808604257163460732600611723692857686158076526973767407856234879330956576498040678203866169378158675735321768205669614642310422317)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [21410098447684564946845087750913053452140551226,697767858859940208169148601701586100702228087263857663970527190193,568963797081648123162836439464233278847466625132986244903494766724827188728109633453128814616459285208348,8478221253777267346905581524104411499078425360607485250621126789893235791224300843769472686857547,10029411165662833107743023189433745547756201894913010572623,2308629782487594929596852078492262933470544,103056083935920145400690219434379850889363035657949970096725329,20608195960251656454001572108049746,20608968437255940721986828655664467,168826560067401887800608888268405087573,155295878921107452518381533719748243600252265569668,69453588510943374409525932551786288921809890763297997566559866494380516325788882620547613447870848401,168832483442229166727482911935720463763,46606254936626616896477123625790585788663800054739214761762199,11330041810637965795121969092242509384863980953,167497332071614554076065851949775330715,1075146929833856964441678145189461269359568910224758942567193025858879268562568052644802854250555440733649,28051824880744975574106083256711795445777889816632289657720001611678621141,25022819149240489847582151385912050114774375894,36159857919100686625074118327769125834865023971332300353347061,69453588510943374105850516608015942062206981895954953086847952125951780674454077977622626376234409466,591068275459996464105012166340060720760212483335269467937872222040304260008302426814822590250238701567708740148370943]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4117530032559826812652240287276607935473679762138039506006308092694809438064856354975722607527124404107122657509611580856669276702170363730654750796686936994997422975342309748832341560875219141340400985115380859583198202581136370987259088796335646939017635186218956459609106790103639181735195404090776859922461250709547654462215944156123296251260709903702214670052021976357768329565008280456903068616065098586967556271846982479882921381651096715111454041090240982254413721510838806817124775770136759144030445320307147615287302943555148221522008714775508031203933242788474738047440763297538057130008443703513431877225411283794867245621164948397153301926864421848997119626553996685421576125558721341629692624107238388790235681550140000345968796350314969168909302089831905744559199469865090942556247024674830462496473973818678825319843704610271797213731636290461322627909058357964006875450930712184628288755329877083656704859444454623303310227946686457263538745716977126582237002734471105622934442884692705407677695954527193265292367771035154502565641514416508499176801962223469591647565360851631797050054777274976567694537841117497424069519261986922549247805567837965182738703953725240186858788171389514121798530143403714830986212075445761991162421945292560206164127085564598912862314097880997483729374369266010908961731219187649031458953249503042293568643184248922231425483316125830752026482612574615735106703895890730962852340411155232766038533317151282835805381889208348722341514682192535805313237507593269015202576050297674462335853878128412522556325424111901102136831869502111331274995954663152412786529503370497171916284401150333567951634472749701817697082344873307946962448846688060394641345146758563842295976834465370915920239699411828622359461385874832990575336296099643458452776124886375339833950459221861105049272714849349048844015659407600995468802493797001271151844065662755796242419027406778193595440678207588522636097134468081176026518585553754637478529000247617686925814535379522144193609124508568495568144108721523148621609763640441899761828889658925797892847398869097256566616465130031886872220374494549251003459312510382562916878966896943226173984116843666868908220205478640012976099183814626974039748158426909006400412809834061055306702526246951512341804569850878934544965743924799763859493383690121714569865361314901642926571624553526268496546403461587843746699614214646164031114408443938986903553020429580271451845167818051684733785483301742280157118832693506926243829230244635842913014214802297265915517751191840962379045091681355561878181325182257321880582801764045042688554440679588084867892613269243684006398136488329657455449834223856817073448206163776650660535288161629723718939767570360108868165738752926582245538498150016560071382143433349274511466539755961482003166637394068432464346495833447362148)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [30505982130228099601593103407554086,33103031852386599208192030580416099,126335341539640238089942643651767614172188681781631787655300224085723011338668800190029415,25962682755250377268998695906451048,281815158995067740428888890052562919018,20122190606767415188096556566322841,40891804031323239267055699486220049,126335341539640238089942643651767761297754954095498675243773676103309771154190737355153249,3773490297352181487535102893925,91802564477786610939551109312142553323687106541864418520997739,29938936276057447151195979118976876,126335341539640238089942643651767614172188681781631773031926249121389463352054285015818234,1132574708316795968929658889488231364567036,126335341539640238089942643651767614172193431884976899957930818307948636869930082185093117,7293363318422941224972169234074376563855953798305165694268099238567935]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 35078148157353603136563063950493575510270731347378441605122676620379908360890091914102773667823616818078567490814618260435557250084770955861050228634964836298075437593713363640828362208302487599524942832824022489316454657852919437117367070466285111323943460528308670676870531713454870324093443256532932120424783415387895654775009753099630424818068655327668495055928368019717532418984164212843284096898784321196497373408123995828443598976870791742858439200618766845319234542592451937082623912666209115034034599939247451647605990148773379241378417399750629408294914658694352373225893612516935027556995162362788194997434836214637238092524738504365618611234728702488146407799872245475816542657948325749280247369916480714987662328114587053544024443447707663939763931257722634675418748761956165549230619414984560654177742231658552377529143574390934984523083253131053913978939591136280531504173473309356772010551026014941121620452197737357982591625109344037495481245216658461457840719862097105605733963768977546073784442067203620063944253328976249882535587384637483718354710657538730869801216049039741137145627810790452321208411576720005632843310166779369475701869649197441847291916187991909674975744144281154142359756754093739187035400218093575136472687199037736830142786438617724069400942848653700239382393019126923333534245732341731156184492372857649025063433627359831280314857153282055262255754654247221636580557217684947704779008019483012814905244351008874463354671295828236595373204109647784480644354558567579248563649014036808186180308736832460291019446698991444153953956855616125318558696768595860665534425011873870789070529988662125943076579957445437916321537467675351581920931162534263321147929086896320829459312362885868698808079456317700011657226199484137849300975862611120818701756750622929439598889597549061713486882935940630729579870651862075367488900387985458113568966343653637386072236622370847204363792988644116262954501556293293231268893053444213392695401963233003101120185365643472895603348600970554559768939437684658011597412069058357056261418240135035075021907046211152247698993764362314429083635558541835531439946869725039892595373232915505351850696497305285884441539236141294386603891844394707573610824220661031147318625333383428796836635219248312858577620282605325491417666472922401697732525495804636001991043097058738630507395242093296692634662627119186360692186410349079761084961886786642267999656681668644778181193435218699320035654440866933345288885333135767830271483828248827012870029002578061609726765153980596591319152536543917584879000814476786553010806234016407859394148679956879841992195872353409832084917633208050077219569332669940313326501471735348756829149129892992440791428730157206201349050302594197654185099176070360160867610980056801380342395872920201181481849554780347461584025773553469545728299902773178846027040)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [15421794621538115001213701617647413839378501194046847293936309707200862225592563638287,134831242885678234715287371766528832235170915524624,122688938001,25962752094407951443180841907822610,388068877769407265973051412,11240697266397677963499835107559735097828089880,1383073044360969687621697006416149632786458,307101546534334974142455836,10348547685045391043256783932232281777516060701,34401432907372293261343948778250271,32846625619112881364551932708846466571455512483803271014023078497823231086940403277858,28051959682124217790797784796602101399691496466287266419131962082683428900,115709616166,39025871806137618413308248242200616,17201523623840541539299230637105193,205712778838913311648423129355998101982504283548446366685403914282,6228786307182565075837335612246707008900608787007746220080,15421727933437339824051155698873901368696575157881801179837502956015221096209254326324,542845179205145983761457210,168830779452394766372252842492775637051,303082807254493345260005144928639524924,136925088099204199456487437825173626945,353584464723875827563219733036420636745,180786690877116401986188172019386982502,281815159173340778526134768148231233651,24844413188981310638568405450743003707817205877,10705403158382752717891991577393853928930058369,1922030465241947428270996558686263389495431,35421207493800379326607,9024147946090807727622075473780297745745379743803032248472,426754503997075399563649318,30830500683886526202271074499338535,26045109764504645928578820706050346,20609424062054540361864514261918121,69453588510936908903777189381667922092981073543807686529974288363694555877779531518247011519761064368,19797880099580583540143125543133617,30506011840787713996911619162808755,3179184781248341435960600043957,285800814840509416315214717268281205174,69453588510931437255351319295133435049329932653911079170565112225739200963757318329107899038556070327,3486190284213278529707221983672,25962722379003040958084526076076473,148889113616948763062030858734615404987,20608829785552950962052494952800702,381798440465374156293660937952011319425384225141184713846325551563,980098297466357026290526450644213560254927,2700649696368217878152888342503662612259282,15421794621535464487960558187411761555704415929517731685455761375455693701721463300563,69453655358323932248680356646509188680704278932552392148689511008949772049514432897047007812313522654,568964344695357060405568129870822978541314902965211147027138905907064423883865665709260342591835674354158,568964344695332603042901593757396574851919439948642572102061817017532722506057941671277193395279744836081,35038528733493932742816269703069348731022806845957901005842008938640704863759404402389801875631376651896938942877759482995199]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 214200811720157440289473611646064749212825941639527580318217845099747359350639434948403584975029257593676483679422198782940445300837091103500056745902396142308366644455932041347214521594521337015273240144849625308659320348522763462122872281183550577317928434703840729563536122037418342643286701168736780462869833253239258135867311765748707876384418345180442650530009945785211210155811271147619629749875000258491685399624081316270182197607361918104212130056981554486924974189170305429064950605352244911613480090153496796428979441504107563634472035957286745663249047639533891305404465085359874466429571934055166871241680483811508165527694647248024657939471993114884750601250442628646191952053056451582846432061157543662158345690776257545653167818819599317097786334484654105366288324844091607548311305768133439180962466934759256446252730360728088783448720886982694386545249360399118436291395243743634396923000608479277701348455339289347565898685307634316422884686230628254494338770558242859036712820535778237635027722280912629216089715097972842659684681176864915061576932146714340926441771538451247935453057928914173462880636173330037229794650838746871089691221402763615154941993406057414593116436654771261953199952324764611194739349796982074904766471378577904663343563751537007706035888967930753656386995607019036830144334830360618255456585972853787782522695054819047681252787365539178125020535782957535486690134677740230518842750583850799718811786905404326090991053806173185986391919870757398401977081958105467441454474558848803237318108250696330334629521637842262670007442102509763542162040515938428283462060442566650995272715134123494482787560267713559482586585038532812526986257120584921832254817330678711180448626060119648220136247898495880204421274914061260584039649134128230962656630419206546938729327200015440641429309291494114294531682147794294852771245593371032793546216279574999429935200245183186174679426654414005628836737929094346945115853347412712891508127749839699566227287486083702066928718451581030967388011059442883219265606158737770089543627022608094944718502566717693279293077030220179958624060516685137541172912562547799820554215309503349965545077830754044268074861779002761444001437740449631668378581747904972977549042932516124123268072508968938211965087274029401421655525858109091463046982227038559936353392158470143311335061244880142548311328448945527604020320302195135130784434697002804141850132175307019360588452115742813049886173354088030000746619651110403214720961930139722782926166415953151069027196731634266946488491319856143490459688407878432071953989383580974759309823475771115158860109881989156866830414272193076336221616901369021630130290206058606928667812167595717388129247921645730578060041909371385610848094196364803950379447878682183627144458831437098484906964118273403785311558195795130341590393120742163175027126261056485248799114850597268858370303647881732913441816847103781395926961985138361881596944361952376315085901573916166550238415552387100824638896091625870146291885730493505550338517387331504)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [136926062239201890303177314530290049571,890309567208051599206711820882027543920952344981264628362879705640,25111423198109535113332885581654124277511383157483258131882546,35421459800942292017723,183440278832886201201612417223698752063,7552964202039888681551870985883288603421395771230087881280,460617562613519507898081861,3268295909090913988742438036356,2416733410593332912086616515464,18824324472457735318339504377701257,364893693761943141486537791862563283850,3169277632975053034082530239371,3169281252668854067275066942349,329669314657878820981351927800232551310,329669152269845343660619731597900784527,3486190284213278512100539933585,3486193907448854429451112424338,30830530399284352705286530546443155,2069001871613459173593639282677774916887444,4753961791635416667837070058389,281815159173333524528423154010167714710,92815479630535421883995664263848895017540053312407,4991675296792387605841491698584,16458891953818143886143477998843851591206937497,3723878398533656487157964776346,19983776307063703390506008487597511636887544732,119640661944659328703080224288400221085,110282352043646277770117863172953916220876087503233894046770078,112692759038186976157081186305158918002445377819750362874651551,163707095463903068420109254433208756959603638674336,760349891013496713359049757315645183597843117794272161,7293363318422524464009651015426107919428819923798108589369661047710627,134472423808343525672186717381100619281996276278182,1484768762309636777781486467820033495605395628194276263,3424311484634303929540379571399786031321940620432033420537077549147048,1101580559825538052688241634982946502166177450197296041,1897367390613490249403761867795857021775997789850801979523880817044002605414753194,25742245357139587072065261605740355778358387068479534230511670257867213298858229769132,229802758103218512212044445552825504047262901722280995739334829980099625231277,494488146420560816773211055,2060145019191591904061881328560,2060145019929749903983484871601,8478221253775810211842115291041156389148619782791872905477193245608887480870623467581933202023346,85508105368150102447628187303475393256964313162675,110282352043646277457852979897662430396886672847824352720462772,4009597853895615400948490584239099676461663209806379699545404361229247480595751862,2896565264570584359434665211514711220233143,14604483842678171126063670352782266,418004764329531267947555295860875144465491804756896242104697889735,8478221253775810211834877843644218145670157794666879781563124050263348412691704521600373063001039,10397210095470824872379053607576649826121299424510351778769,20609433957118720308205377103209428,40242806535669791162333527121765333,290175256731939309750330327,27016823265510902063684071874208728,2439292895284697113780367519742762799277017,271179956122053063819099328404272194522,168830779254309850024845203590966682588,148890817963349795926055152640149038045,96623378595593419558343477928888088560605629567071040967025639,154929522322541468982087363342101755881785834873832,154207648707907483289269317788803277802,696978715322273208258412663338382350361579,271180037271498519054347108591663326188,26936109643867417779956117622105070,8762912169371864912962428359255024,92810974248347523759699649386025763366454081725426,9244387291868771021079053049680771074181531496213968921595,3763488853012987520906568311805,271180767438244250514482370692709622782,252571494337836327962057788016167396351]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 7242297898511408474126631364358779612900099098490512440310494526063692919495455438520166694148295490082728165313424466284320306818958461508556031168586167678007784483716371157597441921520490409153027285405426169639921607606471856154952635045270988626081488050691467420469371761071268985832717152485071972032915523985650300246302549129807273029962328831575288056630916085857661453632328515008131297328529600635732959190782199537818685944933377345859880067150424774283060916460723769084348468165990792987475473793019181115441462061219956586752607458206047583942379397992649391491286909862860153628613499892031267945232851143969850201969101338837648495480902880573824836209037292013600534905825946157033616442668645073400912863206590628174945512044021544622761225588196583993593021374265998720175555170878946533064109237975174910454366185872791892584231706237813668098366001391333013845764463740272789954674665535807238422786720622431777646614293836696005431872442201178707751790125405241905027073463631562349459571737694721514839982103433968687134302447163455089933305232076055720384820508838130100571036063578454695429788478448834771237181929909865730327012449356886883450188280466176641939894779769774394673275181579894405961144924139155471360372097374500822170678070759576287470173839405141523570948618795049942815383349322798937414777585603595674578296920013346530411781693144108009502704596036692880932332451109967848402337915055958433134431219264497372909681674944331460499913900756132955118923130084522738503813672293927666840766028061561559582888671709464611156438165846858373247449584809690472799711155408011594728255197600654271956843126983180074567212281418466076740813161527622878774426490529939208399188522060019259797071271548682363871550340217050462276913296337708343420497822850840193790702969744696225411313785982191300436280671999497207897831897809485723961190905425762276273279183393088504376348004114243377200437884017132601481773378930085466307831701124742980241543108816201056598789852062577438375979430362043531545342470102342932068845337639111467860272752973764400636139379575845486087894422982138948683609511917909549463860364228786791529482991702849914739574540709770843506085579185584830086794842100318209669204612536041025072281345702376038152758832176856627781071915794604593849133705630411615035366963459586267499390789008405148336887437116136892180719581706007293919088965742600344071096721827485841361324607834915411620723098647296364705732033315002169640991913776188196786500182868849947544204088432226248884354393766935801209078853776690210347384330083933995602851637423691999307249701796656725270783887276868870547716221859389494217122283664489575897596217668940592234270521916833258610138082097397815685668826821676919463287020034866819938869525240871543418087248593005001710296635961993329839921972707163716994950155476241877541583316483351631186523264154818211738957164941709377963531940128449056723190412474817945534996750264013580063227472765656742618073156503126698619666116479619096456346940875436461662920060788654125208696472797379052879280878020077976754218761688442750483597977764502220)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [18175138702312110334446562901926912,7401395629124333604295251207168545652132451481584550008138087275963393,44217762628805878349397486129554434,155295878921107452518589516111337754040458078331909,13045727514478734424337981042334009654762817746528887710736,8141604095638547892118309990171948469500227379693858661393,30505942508893287263506155704067090,18824324424095979590810715439768595,168829156215831155805727833967507710997,91802564534667889601385299111598483476170383717838555710759961,996767506261729140419416827554299739851031915157595166,66690969631197032296141588486259545276733544048763995127129123,1069699889406013868998261842984,29856945022911246148004798448313385,108679190134245379374531073476263069138398550638346330757145643,166987892019761322004197919352432537233006940398640,138253991962742876746082888319190017074,4753995642296361760984998618163,14317775398830681631351659057168395460919960633,680645160655194686066676862903058017821762,26936278010966315509361283783074884,154206026214182859140728755763786556487,364888988044835015278616128166884975693,70713415551496691302927456543074248796921019621995924875748431,1496454774608204509409674112781357067067398220521706487875535944918100,22392612142872231752388036582810709,128626952476903349506499982482073733491803029906519,36997412993723163165631924589044824,1776421706826680192610371600932508347031515489778123163257369173162404685914183699064396850270,33103002166009043196203233568367713,383589347423470891440185074147261883517813369906781442058159956129542679831654,28558900489821015504082323691283560,25742245348091783785665977432163949692004879927334894736538998878234924623328661218419,1782779950911001474832217449589,1782779950910965402052049020023,13560280877932103497444412770266746241533582220033103504505,271177440786321753299694869087009907834,271179956122053063819099328406688113787,10348765465759652496771074175755798256985318524,96623378619547431394196976758408742239609205657519064949204094,6228786308278691303830858555485959812455237087472497599616,148888465094892210810188331483708138625,137394892148245466316869732586806952464659808134278,30830500677841159234443774994195592,1677031139817756985902503183017230333518985,215531302575405601540784089257597281338668368332432522,30831689114788491990253233103578251,4040897443360881755720910546061,17841979215916095262810560152958046983281976463,1383075706873869063407804656958639217976468,2967431068788285424300935087003773916554389,25962722369331634527283676212896918,28558870798603771284565109798118551,1383067728422789796937800692584032127329433,4912451969686253803995791795354,92814542933886252825490655206159249774986320094363,20339662682807068502788444093294119709653083293,546329209269126762632302446688593689638892361587204096438724306084,7185372117009398029274453119819309335642628121213823821926423788102822,903462355100236601343061936721494538136095802498515486730455884971,334986226631124635566177902758120957101,33103031856012343595293780866770094,2177945404801116462586411520497713007830192,271179793743935201531046476143653561521,2308641084819890700932639740295612485346482,204715715923878002532706965746575615157,30830530399282434243902862874027191,38944454999495775440116882653324472,38944454995868555241400827590485177,36348613582981044305651044321109178,4437049137593412180396773516479,22068687851214777970012095779480769,3763492480381030438511077401796,25962752060549764190503218990458054,28558900523671823878971075670353095,137395427066677095457646972267588914289944867284170,447606166437974528901801482594923707482724822594568421091072648398,271180767448148981820602349378037621967,340967589768467038818284675020812657872,33103358709663842742498945082860753,12163225700840544527145403180251292755143472531969605379285,37484250257424161011815332364723414,248575858724876258672314448851007907033,25963197756447100751516811624719579,265863855068857623359001335084450587869,2308629782487614741473922008990699723433182,265863855385767855564563582384811287775,281811183622982011441178835392545432800,29856826164950110480574959842731233,175401428183101427229613827673078337083423846737124,289786876145964189709578563828674340069,32453915510861569230414072198472944,3486193907448782367457418847474,36348613611995264102502930590770419,405319139170230649360880677594419670300630293071928242235258123999740930041079,40891873363218994148024470375015672,28558900509164714043599923620652282,265862394982954168886102676221156926715,121319354978374359577964099074269142554329829451005,40891804031323239267119471429133566,28558593477063904921061311638414592,289786876145964189709578539635391997186,58862568374311256329405420677104155423026272332320249501718621103188976900,180786691055414826935007816193742939402,271180767448148981525418415401665832204,281816538654496022417107622021683225869,181245115454922399173920214842192416816532108354831,281816538773337057115110561200664225040,22068687892321207279888501615797522,1034939117892495671949685230871045550216645663978686074359808561017564969386374618174267172115,329669314529122175530890734953051890964,1484759985806680731905747628988131621336072186959766805,30113250370979967816701276252607834188360383412009356111584197204350610757697056023830,16994431107015480022499488585399557982406583582,3773387536591478903402006684966,112906711155229565046484294556570112137234322367787,30505982130228099583510535177151789,134831554992693756409994484878201750101640270619999,4660951425691759962920460086365114339051437833179935984952022443329335995877043336177180717582960159403124066,9490890026350869271442604719731944441832698203312396689506043944202363550466407766165244271083653015122100490516755975131898084704545530830777329151]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 22180517261055396708262429901053999311128897231245961946157727070172281938030808180279195889338297165810764480386181099627512282673549129299838617979046434449854574678927977847319127477594656099026319773341083821515957877282797704866717307354806658490248516211916042602081784753713055796692448605593316768411280436955926607866662814073354502267905092124447214276286057489908058876748580501971524946363546457467164879798211558713329620115036087304654255697357158688322188550551257167430920862950856907641493695238064081960574126082721773109441150964852485024947880084151013746583912594335536248819758232262053227290336551380642018594491506631731167123465596378885013789854370067895442575059033122386967147003239318633479721099016180217937254794424233223270333826899040921477301532177562320411984915693221878083178886500846757969636535468614662999895890020425106268970143848901963193010636982950877967112151015356772610450332770768585478105179725882112931186877337512220849956737233448013103535475086557492328781278198495287727933069374483330964243663826439417262091678819251826467996655595314609546587139257500961660759975539690827090517492203796954279255975695994885988438195892858334101266147909894548177341255716347741742464455167281010168319151018554439364700795199872446530703319237647505101975744739901717353927039242242886086170957517765523715560057789415425526063252751568585588583543383074794531244422625108204204642066722366006769525052980183178249435593428387592643260469625363013088838575287096668624723902328438249299420939330262727181820253037821083151938372664687519225048944247246294956972204788687933520492386006796535740378689112543706882205963615186160170138877697447200142329751219600965804645626547971764918968816950686898424482911760067178381986965399351718356057029263123284129733749939792762346119321112954656104343335846645573279284068423241411819050494293468239083550994619187016537275286181192262183931975693322720164481111580209347752419741105374151987486594236868319000170046912927676634398373914652077705392342053034129673448735674003283555608732219554071048180357093229733749155645981760303614781183500243434378747880964077867063308648015838511022310207093578462710571934568463664934132365221665678381500270176035235206897253328117625949952770688840824261296773091504435214585455050142953694756673687132054673346407928852223042500279183935442874606917001797808399921245813631174522262558751987417767899021733386722788894172028440855802365012744746676848392618022979678473728546098041877111017825024384890289531280025120170005069651800571145174894189150596429909815254120223930113340038327510494940594737462753588311388426464966798894174595436521116568691091078601745520117393313082266529033116403669048144390179127293550183815578787770122263859501321530528646375122615458746812237775178285617397216503858853974989981996730304545803649331499042204226583118584560312358707426032512715574172684582842025753206928775794153106246322414779103457811688060982620952051496605256370189005919291561648770375033623093385440844941574004570928808431355590979950650935242552484118970168034449698991489862456143142440263692086532893798556826728656547296434010294373332466573746824374890341714639661088284200138404087542300198282926506888515205488969020)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2823684200979605895124291547766146320902205630435748320266826658141549412576142919,8478221260242590770342328469069243078730364787884751730712053921950535202241486414203954449720957,1548334354250621674399268147596944152226225779989362613067407883750375420608479801149873038983,124842703711867941028282352146794466457997467048946507807407488923909018452731919660590807,78930634136706713881492841801656200416455213885177,251787308693399508686817379562502014551384293899197616393203885930,4660951429247210545271263679890194762575522555662718169662421810035646582622630084659886843118654627732629475,9244551933682148928286625305112833610471177941378172266475,1263249784409239235124901537305963809581039,198374868594651805587525203716940955697198075185184613363636083889626268999052891745573505450859783245779296730468524376252737850437668022271]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8984754725181725112646493645856105119276987035124626421578612208079320717014132036764514227577699549042794565416934266130602826053482722845262193395410645570819395083949580229746299566584810175725253055255054920221856950029023020369034692481962669090201008809274928680674513246740042155381576568744654819014640007853391563788914602393643780505867158196293474483750685859689881817245669647147201065820674028587024364205002555941387536398047048413140859244191575225009481232707850252190533240720208286683182392354920742371453686516729210012023549494329703926286082608771064664468565311799861965444698557042204302905543653900599880546079939549865808524899266785385683240058564206132983534372794642804972814099420626937332292582552415160697078563196656840102006563789609129218884181589860115211761867298023449761391450449356878560367617337197801887158221315518564210206130847625506625904730260519621958007078075307615559194189169814781430089949267734886494139016429257137086242741156015441377459179882902705265206799250275415800718318333049766422897585494970340683552165072729357529441049221886032996572821199833046196825593361548393934112473158583613880606105124755089128157334930281521979471229351720132176467819560980554747898735002466865643818113812080744106674622559747233148510373552956206906791430144669678545351609340963968012951899278734791612353419186594551458424409216635357591063626684812430782703016096180641289869450970919043605403288997807393354908414977977997443284415890946214061244649239698506419369730715001590044663530204548060107541272834696999862947362100827380502315918737848687489334174365648658212191109553107459944000410185530138687903820061596235765506721853645269266322630310255712164169305051788027360398176695696523066529602937354282639403728620418278754510385391206052429440222235610148878789757833017113104387857026292705673703277831080098666446339133646703286107133791994767436636730479941008816861484092376827871816895412157408853894903886340182782404491269928456543840003519862781533208878773087677581775716594384814011676352766006642189744588971507519500301202199001260985751076409586821789465372802557027629238661473141254346417111466759311142528409626241757905695016946475543783644262234794435001354646022558205035077772814057039740116169307109477698325156341545136257621334755658429080038635367932119249920596297911559192283052190079471698998711000869903518686133462274665245991561607148604965332862136106488742388783735336912439065378307141878682195795770369613492146973176008993775895586782907754784951395505640069305295758931956845400311550240669392103459076026762274593381233465079842484783327877168575459314714443753591436493362937698203044399544713078126012136715457978930244352864120315076201128887967485839511951911116773492574408929)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1034939118681956881145303768196929086759077732896087857752936269769352441679868947046380710333,3971618733553301714768620366271,271179793743935201530920357731836373440,252563705030939839641123597313348872642,90988825629423440748023746096770632027795907946949,282480259840117746647797676485285161414,17841979199966738546970896150959057753852094919,29856826164950110480574959574231496,13560215024860265596188939523917749492646130808865761536461,658252848900633739451809688015473948504040640056392952400847579602,180786690887019920381739585985157638611,3268310416200443119517873318357,2177973983284185192088931761632634967271894,3486156429272598746064541985240,2177973983284185192088931905767614252427737,5516518345920857878089835915741,80356661767205336419247791762621884832238187176470805066394079,7293415974568358736621074397390665544833906601754734579562122202851809,40242766921589124326005875112585699,40891873363220765341770686139247076,3486190280671323505973948623334,30830500654868174100515509490854376,12359181533393225160581029768619230363755877370304786770416,225985959915699185630443369602199235057,2700649695394573048016898254708855166872050,2308629783947948232936842063320129469688307,225985960004830868458990729612585249269,87584352204409193593320462038345771843939990636282423465650678,35374374528327423139978554136734199,7562923292984066614857951449888469832892033309968443907553639818340859,40891873368057206363858379526679036,3367464108536527704703445379583]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 71574996051666937787266120114209850255032369726776867732356753841938964523095249240905325425217849901786206387587805711750041549738364495255919577510754667104265357073572716561519912487041857059563032471764232317136590670782856185986829567700941246444217124709955080515547133521019035123476046144627052447254980878344924154492448407828721518483741824060527981761787289535774054905893973479284680410449237225151962379570423532073642098390026596036924159156762600113169318141897778335634876378530886705138224779215990195182470570765424594437538483339308086242470612850948355664190122466194585049778094790452756388497675081398456183804252086854806701794479196690122978737866254733222439800631484374765975734369102574968500993049236499965381790677293996654201636924515613912605896393165049845018709935641420430158295106295940834820126557398126056361995013461967227692357520611062375176124879784164671810450552786572213770821484492829073267399335158068145978128589423389941167855214865967918834564104994801230232174539348746688009194338283980579778240080418748863248763021137997462413116677347804516838686094346482730254684421821935088207866698312972825012999982118611580840502957951712917608354934457384231287272179482749152117687427868425999219122316820521657143211013446352373603862481305656021391978608734770885665534130313450698917454053707395385115524251853844099715941590530846542519403961536053628663781625720709034495585182413396574266853479402018776884467856346731143132698705050808571066679018898019826739839231908161689453464130975384404783027112973246788559154178018788069820975099342575370610782463554386474233164789417478052005445803288910395174381732858075094082643232332846153438540661550716776514011569145364580326325574527036756288188614536643336076339286336185023987230701555397143330659441457906820290450739111031341667651442312946104600533925861478287172589543705145679721253812258747089465492823668068002526183929206651799291701141054871870143144874873216681774557895545724599119285793230860692813373793811207289822358153936702365984150588970628478360869284252808991678542376469182167570385085648855543372064405160470799678253206973418446372651404492917113770373739469776421014143558587578670271715935969330935717385849948674317313332690658101317292008795453574163439486492759411590073143684751979883952105582843300238512030720609275742627605543052346407455617884262195154515942989113045523276966415846892118603401819959815204187311318934072161567679536455878489556581051853080592701769862884508228017966011663265276064640226416815444240257468947800832472526120721658266780831040709862332053634559383725941207934541760388323877918971556106165681346645332487938781462838644819149251885076343408801297736841802789152589853340350142334457750664938370558640983542210785004218973924706629091715291381935581602773612116118130950460673611184360115006511387347379641483919787461968877)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [5278725039999900685954051058176,1499433556519033405962814879445595910151174740276974324476378832100021512031106016444552423944,34401432941222511394496344577288718,2700649695394602796056607601371762789853714,2308641082385991635302718449500093135727123,29856945022911245697644836249053720,3644641772357612848886253529626,993848156205877428237341806108847068824440280237320734,307095643360067401065310753,2983764625483357318853965476566567692904997,19447632862235581270642834838750124726285904422,307102727774482833988266535,506618442399923464735015644513714764201400087763635661734215286526249351391785,2700649696043699331752591019693786949102125,25962752060549764136460023461882414,29856974723795764439373782738971184,24989444016599512308080211212937778,42837360299877385333459056964807219,1307705524235362103491457352333503247477071118604857828405319833856569,3169277632975053031883506985531,29856905399157844463059628914551356,3169263123504034410500541164093,923213230602298677145461053304424583708854644412107500819152382533,2020950569119281624592320395447563986580041813644757088433298589522200206070159752621995600459,310731423910927149884648012,21696115886713367581569410883856090192613504910596813965339220,877076629774086410166747934271788569830662515753605264844727102037,310731423478581585657080406,2308629783948027461099356543830505127422554,20609037850156662087422207643232860,307102136325647616044313181,16459332959769405722538126490351524874828229219,307103908510236331661470320,285800814840509416315214717269086513777,34400779243598298606864944455756404,3763488853013401896058120710773,484816739863643783375563382,126335341539611288079795560409063177516680378903648193131660659556332972015099897939339895,126335341539611288079795560409063177516680378903648202436500068483589473802047682882153080,1034939117892554957499374736772975847860126683919296848335342291291912648033655337109420092025,1069691426925276478632840243834,2177975977126149143183106119928233918474875,1481077686832242582297137764856648096295548,265866208472098048201201292958958627453,2177975977045296819056729201299365636352638,265866208145281879158458834663489677951,180795615781165135399341860848539019904,180795615781165130381827477201077152385,180795615781165130381827477201077938818,265866208075957236958477523862554159747,1034939117892554957500258214238422410784734645632052444497413140600040438673075967445648386692,180795615781165130381827477201077709445,3763492480380742175149576858246,180795615781165135399702148816849513095,16459332959769405722513950925798587449825405576,3169272790188116745079097404041,180795615781165130528878979239771384458,265866208145285504607391823870806207115,265866208145285501951060677256630774412,180795615781165130528878979240308386445,1481077684479304749297151660751038913456782,265866207828353509080889492815659674255,2177975977126149154066095133882093396306576,2177975977126168965943755270088110018931345,2177975977126485881012253902192330083412626,2177975977045296821475762044713679253416595,1481077684479304748087930711245628895603348,2177975977126485878593811967150514005093013,1481077684479304789191703708033801678760598,180795615781165133038194654805926062743,1481077684479304769848595464308954040117913,1481077684479304789194360003107633001409178,2177975976558271400560494489565884890753691,1481077684479304748083651012548743569517213,11206367741048326367349957674280907988922583804790256708254,11206367741048326367349957674280907988922583804790256708255,4991680133380983646120796531361,17841979204620172317440510586376062530946083490,2177975977045296821475761522243345920305827,2177975978505699635162440073219302025079460,265866208145285503574410193336183302821,4575714142751846661379519195814,1481077684479304749292576597932206823942823,1481077684479304769848595464308954040314536,180795615781165130528878963847145597609,2177975976558271400559461273739373551561386,3486190283032686928780483111595,134470283622853598205993045423719887352296622795437,134470283622853598205973222665727500704411877911214,148889195410207674898333671848259562159,33103031852387927499872723498969777,10397647104191194139651391661900890214240919454086926445234,11329464629925234794331211850185091446995004083,296348689945574140288227841186072373810432578909481652,3479275619725248328994404160306048305324993205,80353130969315642022925987306576409718616078107839179593886390,181245115454917081531463333616272491819670737005239,7405832684533175538882265945816686519834525406558329187000,7405832684533175538882265946113813892141415068894591658681,7405832684533175538882265946113813889927769735859263711930,9024147975687509413916631270286270524945682964609953180347,110285932019071850749885490322448063737315348997152132089522876,1508689152025540180734988975487360070122506086803483326,658281774324868831295830105666548188032952714057150603711544928959,15701532284778240906555173642831264095823866560,5716005690454368901857165131662826974188383584447027697357169995295426,66690577303360200516638482261790904947753847081882024176364228,389035874895796473886905487513401546084599933658043460034093160820361828641477,307100366086899813547780807,168831509936067657213160416713872714440,20384264162567628306610576549600668266231769801,5716166946284836228299568360838966575359709739532613703097708374928076,194385115160649109284937266895939258811567102307021,3666970733818021145560370239427627450566144213050066134938539610188494,216848352884116234449508252066956560805078020952599223620635035723598742370213192388750031,281816538674301853677060103835632282321,2308641084900911383697794528023898035071698,20339662694106804541177278210177470583059786451,1383045795187026337921980462064192455060181,4475894228336155276334567800140446351199366220506645356078262772673238,146161493878358734004753079491801666545075104393944,92816104154848151054976786972605444976799428913890,310731423911032703000914660,334986064332213170847234989357589736166,26936278010966315509361283783240423,28558900489820129916229593095514856,10397647104191194232208194734229406543785659745299098774249,80353130948363553479665392880901858044893980640908899718277875,112692759110022704991997990582292823108016517937727807887256308,1272183841237010869751632497992674675586670126229105400,85374812357627909905008914061716273848059907271969860990806784,146526869080799779023711291754851246908912149932803,8631775235681387348429593539800213840495254940630431836932,303082807254484882779267789745174096645,121319355060043456867103959883122723962839407635206,168832483491728631902900840635152935687,20771703161649568810587267012700936,20608839766454406722777650705672969,20771703161649864030567636884466442,20771703161649864030550040403454731,157122845377649535902688900798777274912553754340108,154930592921653181525383373549702742296678530034445,20771703161649863904442656183233294,170161792300233267548738952978619116303,170161792300227221739013221519806376720,154930503598892994246720468267722222232814323247889,1269191417214395205899688277752265770577213814314642194,154930592921679102282676794136247977344605460114195,20608839766453373506935746203691797,1269191417214487788624248155569015771167380030853753622,170161792854836450515701271814878472984,1484759985717521313234981093504318798254435116671839002,170161792894450531034783500685308537627,20609434039329218357397642998131484,168832483650184955307989892561742277405,170161792617151961939710433719761185566,168827615337079103079293005473261759263,12163153803728908424166984909817487608299441438798980066080,1269190683742618832887963838813784952002787356687215393,154930503430112940253934990389888416946657290365730,168827615346981413287110760334247275299,20609156682731536332827301576125221,1484759985717521313234981093504318797822089552444271398,170161792854836450515575138034594556711,20609434039329218483498430685457192,168832158973174973033452199708224072489,2700649696043699324495494327143859666955050,17841979225223287411462933507314387286301846316,281815159004974888111431009471082801966,329669152269845343808517943360749447983,28558900509164714061614321861700400,168832159131631298061980874897191021361,20609394367216569864181315249515314,20609394367216570152444676750060339,923239142478262353363654167443163584955820314935382248353621617460,2967431068788374575327757339838350860102475,155295878921126726405677842846730107023019534461775,51025579832464128154521700634070981419291786868742933830970195,85177525077540474844451286157310194692728722389510759312272215,289791906777763158809924283651164089176,760346234984416999780518531572214836613477725193382746,699390463299542534928557318597168717412038457024966939869438290782,168822341306391234731265132677156350817,29856905399157844589162622336019298,402582038136814802204470117,281811183622982011441178789212788632422,11794846019970925699045945540233237974024161322063559666539,33103121022758153324481315750030190,1272183841682895078705379553907028015636808184125827952,307095052920141854283803505,319035328145097603719424473507422940018,20609156682729027359416502955420531,45191347976164323072545285265435508,658252848900630744104203978329943090051975988034344167567100750709,149449872328242983190430953596761709440088261798776,6228492938492718283588934609588521037172311499564650703747,15745709113416425623530898255427199928396524425,168822341306391234731139029692861918091,2177975977126149154065061881995973748075404,814231067862285567552821423947854570508180523594427281,2700649696043699331748901670879045037206418,168829724965197218974504329679434328980,2177975977126426457471926629196284153047957,29856974723799454148540271345183639,229802647553952258207764115391763098643288151349889111632716718565772512996275,659898353335406177462019845102274307503188684172344686941207014344,13350953913623580747783939836952511310856531340133506342918663254558790289962927534465724252433384,168822178997587138295674115818691931113,11330145291040601300643868512922575343009049583,11330145296357513283783532004537803584130427888,3039141156166352542176769330926046813364859509196611175128516753902527019416419374379885687784952521075208159824845781148656458017791]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3755779783615769553268602861187955719557422722210071577562618686101061135443115077758930654916328593645871806782203514143760985906564792057477654279903746773762732868781132479521873390944823148764158784702152714152909475883054816023886703560480540217593496645170600494113336905365534550127431812872306956298029352962295044372903211723743148971572919380930053073563999615472076730962610808348064554377590771427629208078462355235732180598647958740068084191375972283211206950111290213402944891426365955513821270100491506365861671427718287540507158326227045932165018850636167862142124489600162218216036420992957393994752904555494375870556905281559660648078795990380665841679368796125306341729595396991102475477583556613439917970519666310815840978563564136373332830384138252869487368675983688712716154191925097479197431998698139744973568365449294655230212604860051985770478444359092519318655909678971079861788907191149440629308268136339991603555596658760848840073816211667084314237230277446465108499356811868470408020015062260446731083632542001011116968825207139523442239144816549877384841977583006337319230005013481507566057059447042231762513332673372625143237960603999775761740849800871726056417945604069797222954926654031934224777780777934906973260147078797885373271963535094056947312040862625123607283579180797288939199703786121096651678784844975084808662722471280363501425995471540636844057310281832945618857155481326741635124613188903150386747865957693431696962445508236428317788796918796025091598402276752943229154459778365711630528728667023454058344146441569762836501290001487981628417994890970419490534830107427698865775166001979032624042835307963698925105698187458524987098185350392634867821617176103118446235108644382998495113011734328965369830989844741406277094480482346301120049000135817130522294053983213529409739612766089711067692704242174725641036670175383731143406531330312218136611043461620791851547653269766297123936256530960861994017509900565611552226525927543051687769900077835136183286246450655020186383604644276259639046867106422568004184453914023124516191507182685331759145365788091545002947993443513922913582763443833607221794331151845080452962761001688251028742558102805251780452937568716587008634275682398164067365724550162482408268040356265859599955074473347121114666879253628042203594288994878465662088307441219680207242443076030237028411704039877159252998899121235432801598863373817568904356623581900314875125021598752060482988917293404459867624625580893552048534651559541778322023138195190626839679387810954977238785255847891776915283326428553746326829826842198619362236581871895441914571469868470400711150813587456813121354562452930332282847182888741189366254322020684896339535791023779039991563112919077675270197681153051300186820623520497986328049919382644522660533550021943768803560303222919532003696981627260680917541760705831641880523544632132370582132166060683006919845055155588969470441592216212087458189862576574597707278231027436994827704196154403972882509352435728998863125275566674910365994207763377270038812627795569625876674407196020403591853662278817299943033276418504815291073909612199689389846598529582482202457086431362325001317649055834250498415375313161430268796473893664822155001265715360882992872581838454223847327979229942185644518390220079626895554466371048173160825325631362580395835055850879491090250622315658965254337284470887151671529467382991039984945735424016217979942630318817859859465561914703512578954182825081197592815897201527010695814208352756612484482579042686380845119189294784036047270890324457259717319601705937881459382076699089831052088279372206382817367429712622345604611783927465866891821790296280169658332077591404335378878572464742595882965667748034545235653060982621385786179211864465299499955068512086)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [168822178997587138295980360593353124950,229802647553883145007585947794733275364769520803676879573484381612516568214683,6228813244119153518723571763990166960690552828405149969603,28558900518838481963919981738470634,28052081000229876099558831517911776777925966894980087100564223843953290476,271179956003212031039557772901016677613,1393965406093264544066163223861762593303792,20608195960244572075518170858794225,20608195960244572039480577746808050,168830211544929491345733783996891802867,168825992159932977289641647120147557620,5070913132336810622109997772021,5070913132336810622118587706614,310731423910997518628826359,307103317926195596804107513,307103318178397175936855290,307099774854175805069995259,307104203658229471944518908,307104203189646202951806205,307103908510341884777737470,307104203478010720059010303,307104203621991767179373824,168822178918339627212551459005925436673,168822179037181870983875890210017389826,343626045086539456030560903396578110724,348942957069679119522176131637699489031,2983764625484199120498679054606510600367368,351601413061152224214249216136198597897,354259869052722055960056830256759287051,8141604147157149706634442788975014735214392130726978202892,2744207168643302652970965173665825222962445,168822341306396070434471533604112444686,334986064332213172323515015379359247631,6228813206115516428318190507457458707338423374938097659152,334986064332230098318061331511068470545,307104202613185450648382738,760307501042462923279766018925934654297703458390781203,168822178442928337952175293372570578196,2896652329409956463497373729284106960842005,168829724915679613270423971034602810646,2896652329410025789348794786198908994399511,168822341306396070434471527001673477400,168822341306391234731265126079012580633,1101573981061004984466064551083386767594781911389023514,2700649695394573048016898254750637147172123,1383022527611862213554841766076227941051676,329669152349084386507224563260906679583,20609315139055531699690574008167712,329669152349084385621780794946290068769,307104203477876579103517986,20608176147164036831871297804348707,168822178997587132539929606471639674148,168831509619130825835247166616778976549,20608176152002101293577846396038438,20608195960244572021466178969316647,329669152269836880294402676062508952872,229800991148312301051658964156659840981027527783308705021558089090431191493929,20608641670655512716736332339752234,20608710943309770149683607255821611,1592451458905379806025334374217186095568335029465591084,216848352743309435213273674926295659451957219016760350481265293614096935954062575192681774,7185243770265250372906869105723863181196156753656882520368136868441391,6228439051828859405042352602489123523640403282594581556528,92810974150334239034447874452064928439464324345137,1532681162903958846499746671328099826501726679865371954,334986064332204706300426357085250137395,168822179037210885203492598114681892149,417983469899142690917182318765521688584947288761849536179060452662,168825992159932983782949604261438172471,92810974183005333942904753695566376666061112192312,175401428183083481921464366653289968014589962923321,20609315139056564717343308580269371,28050395789628903723804940300043905764024136375175848612507921353814420796,12283359695003922595408359469363752238750938003311918812965454269022870987822860961020946524777789,20608176147159314357288842963201342,168822341306362220511468280791691996479,20608176152002101293575647372782912,20608176137492630274954264406961473,168822341306362220511522323987220573506,3298179350409077466809254391107,168822178997587138295620046229514792261,760307502113160066226156353838544343637126606863052102,168822178997587132539803512284512267591,2373978620878337134093578024580367381048649,921583795474525787829865446917132650799174592574412988428851227979,168822178997587138295980360588789722444,168822178997587138295980360588521286989,1383074375049546552006281383595742274661710,20609394425247961189200049207192911,2967431068788453814372965163949041799015761,168822341306362220511468278592668740947,245259765973462607062687603306033229140,6686488073646421986717178201499990810653981098848483578769409739107678,23594858167529844208449983543747379276386774368,20339662682807068562215608246691031833748188513,694490972321476223373900129275745969425914706137460071,6228756366127978213495789280066876244043513971033116257644,2744205839009490293165354445438215123774829,20609156682730503170982401571433838,503936260985422420642359260183343238364242389124954123178939493827566576610671,92816460966771327545055995103257893028516684377462,18243392610216246188660532149230100561560743290,19492234341333961084586532372498408805895646589,11330090839214862189328221065865715422581763454,168831509767683628188111388791127158145,8478221253776113827965271924485195565139979969834882462459432949584817461982627949529148619337097,22480534233165744511300591344899820500174122378,40891873363220765341790477348547979,20608354416571813961219041644522898,20608988302330026630411814737292691,168828832142977017508632364917365157268,168828832172687578894311466485787078038,168825992318389304531473313592840039831,20608354416571813961219042181524888,168823639380556304545369207983657201049,168828832142987900497646318776842988954,904025729798185970027545022514633017505628662603918747,20609315114873620439880902889713052,168828751290652891131713736049083035037,168828832162799778157782524793465613726,20608988298704577697422607420763551,16414731488647610897215671730198029359977082272,16414731488647610877392913737811381475232198049,168828832479714846656414629013530095010,904025729798185970027545319642005324395290998866390435,904025729798185970027545319642003110749957963538443684,47489730792618483418927881096530847956445424791494684233143709978522430885,168828751290655310164557150362700098982,168823639380555095324419702573639347623,20608354416576684424100650412158376,697754600444118496114372737295114418276620102294854792006285143465,20608354416571666909717002950290858,168828832479712428214479587197451775403,168823639380596199097416490746422504876,1269190685482213088600977230090383314375377589721640365,20608354416574323276894607799201198,168823639380576855989172765898783862191,20608354416571666909717002951077296,1383022528828856267482584420665419450559921,168823639380596201753711564577745153458,20608918974062377716111806485245363,168823639380555091044721005688313261492,1101573983068170063626164492840734770475526778312994229,1383045795673804211935968257373326161751478,20608354416571666909717002950847927,13462201168067369856668034848506476322915622875259474554296,168828751290655310164034680029366988217,168830211693468996842585655985471761850,697744958276300775172881651186248960754707614787543020463368711611,20608988302328993648781280114388412,51023814152115904010667080391894657819029493263169491377958333,168823639380556299970306389151567687102,6228756366128245827882689518279592505928418699537828818367,20608354416576684784388618722651584,79951396386414433842432643607986039858367803718658372101320129,168823639380576855989172765898784058818,20608354416571813961203649018736067,6228735414039702567288263843727918783830951769257953209796,11330145268442184384596220173364579481850097093,1269190685482305645404049558606712859115668801893969350,51025972148327242216305307002888058881641780912222227657141703,168828832420291306329141632967599730120,92811777282111549949565774252816710725364934389193,10397210101682742048904868487002477778473314845657544535498,1383045795673824023811267264422906675342795,1383066398788898234358889195698081517514188,168826235865795940937318631181648408013,168828832142987899464394432657194757582,1677031148093019721900862172993141468704207,168832158973174974066469839248656641488,1484698602648709853190521152855518489741227749243530706,168825992318409863059439113953891069395,281816538377208333506765045753231715796,2991152096371856379651057462743,760324676095552319233418100089732111385269309526126045,73925378528852776188579547210592313542146462529189201599409630,707652133593220685258096935046937885192978794770998908137166351845,40080557159943335554609280177122791,92810974411720284107708908839424201126168291782121,343798406881541488220212126196720085219594638979054305444032243555060578102774,760324676095563211592067280519536732569752117676781048,220007841478445552796772317168444485113,1383045793158785392066285140920559464885754,299836184763583539072085500,2297891170954205177217217211901,2373978623799004117017057022099366553988607]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 353521057976964283393516711769270871124404710042703622930988116554261361220389839224834580330387253971289718316029092345859331292280333431963840877496627291154718869750853092045785078512214150339425110391179657087556243961861389204173474839685206874104044955454360310349975891518904326140292866774455568033125801720213309535242900933353580251505071908720182184362334703065553874784966875255053512883303441239420576866558894309436751741760591438248654553550647690145353329594200793241015046652645809190480630728133470603790658440059208362668484626102000527149566311725462122770007813452538152266594081141925367362532523958305385152247229146347403164597482422984429989863597275529121311891861529592471253758396750259485266771420695390553135739808687082648876192310058103598565949375233686760608146357200798783884203614470626273543022634914628347769886834435864748675285328789085601888335589487914231391059449631704757992441232763393096391239535502112603327588654101487208756005716243575471324467548534928712373071746538840805198647237645513576934356263170446917065552845363622890644683998692366961503234728211167629314775912678364904244778132005872991643121576712649166147961759131195744584433347491584947889196319408757818354651287020941614821965612818463211556900996885418703102332463622442268597321137881393696369994597899295844113033156582758519475755483676416773567242922975096834355786567563206046973673610984937085172336402693334487232223673974545744987528148467961687906072368302784244610146867432774329684037544170773746879248700264426783663327274691890397500472389147113468522870897748800593838608969264595163343616401099420778298116243465390573813170676481707513395618371198104849211185955377675837948577374851624577871879813911014413010587491331975649796154203271388253712126453916464003701508336318817699994885033613520219216103554916108304065802203020719303560765777945789721348973810346656930239348492571658755215003397200717232106840962889290417358335999593658915181404379878570361430320415042693025577038718248141694619153513288236735726014361696738877027077541058179146575207651514820069165715217401150789031619716617009653055011496614716951390040992834745480930553074307785861277233986657147003394637778511607815274631478653918436385044617484696165964608053460454678269972099660880968478625245675153180115108062664465715168514070689470346656131662538349724256344459393492816109204219832807637918593843766356876731363879445194250141220281469803199311971053507172817009389284344876245542946398058112768727734922921470689304906926238195764148008899658461817063220056564815303009006327169153449473290542277349533964217921760516745197921236813530995053238826545533759086396242389876016928800220523202824626548484044864149418371096590998134704257587203729562898602159220359262928358153745653099372325498513048705466807481748722595451003881734065640272963579436253335596893106890542850134797572756805544209062226257487878760069559691727262243113936381817486382240116906887151417846280488618560527840613602678945040801996528431867659947675093614573282007631066587490201124158226473865507219553299966012863296504400801222116021171977033296500167020181059635795363687866360668368476758416826478927648245629330686020633778853227606007635293869216316184102300818603730363644734333990671235217145994562225716448522084085478910255802204245495944663692560732558535079735697669328061850128378712805345023436684482622788016144763273335133673601400262590294602561015422285877362468405156655772898522487749732563324619217247337649321631851969788415877963480985893848692740383456095154392406085022122068)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [168830211544925864125480991760951684608,5716005686837262433971975089512894176533363636137919216295926349377026,1383022527611782966049514387904567601573380,605596701619487764715598848895550277041322372977779728907101416965,46772869883726508139367539220942780662428857380358,168828832162799773877705534324527869447,20608968456598753187168392852811272,20608176147166398015112732627447305,3288119874385482498208415919626,11329720558159832536898331718183812847806688779,168831509421015682947571661931856047630,1383045128463657861193446859416060966743567,680645160655194686066676862903058017332752,20608176147166398267367088855625233,20608176152002101293591040535571989,168831509757813961043963023307177340439,1393965406418208930963773258531811325685275,168829724915638504922364432193813884444,20771703219679926415299347296431649,20608651543948696165912786393640485,233964736305808194086554886627171806879,128983095350493317943826121997978807315475684503202,1511636269095625782332939311278085522835103687785066177,18912414990098512195969680175105819810527981323,229802426886792083409951382495574958838388107513096545093366281335007717994261,168823639380576856432200868437105585944,5397725662351834653604645383975,831064975392311138784827375127092145941089091959178606286350855983,12383833160881864057938335202553369607882224342971752656689,229802426886792087025561982078303078807802815280712400768323017346291597422407,831030827419318461299456884392436336817512652338673426950765424467,506646049547090055659203050170998572576772306438833412451307678439782732803932,110354703344505123294378090776612284353357055799240,229802426886792078588892038453597189171070856877398067451458115406189469741001,697745360550414911390056003578512365758392061834132519475251261411,126335220226585996404612712385610760155199174577061830496869146681869563335882602109317104,229802426886792078588892038453597189171070856877635784580736141968484870500337,168832159131631299094998514435744542706,6228807261827531618494223827915781761316923599752895410167,92816461053865002337526222306022925740229341491199]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 84681292688118086532338988681564990328423705882203272811449025199483704088149307998627882333198335918084514548074835639211457927754608376108690967765522440469268872781444169767547250015021133643580529586718082313562267016150398241519482645723003490438740399649020463751619508060264529808252578273756936240746242613993336316508492007288995473049436409424510183251165337885889705859211039424923634270972862612739981355729090553111951258124839303801972123717488366921879312631654555530907345430210307103643041942176566450525476151504288662474116779022376798151978400112269583198983319597448492625281035084025393536974462194033586834727599319749922472832592785205657577947608598888277872040466721471222760866803713795174863907351923493030257623427909619900401895188944028997858299826638485937264993757681658381830596585499917720789342259889784210990752382967815824310808068016389082429442608443771050650951670252572725769508006975442708325604844650781148667676352760235167440629733497394931059826476682831628038867153833293841575635459794635484683375609263830232245791514986759123069197086251344041785813302452393405723864712108599176198213891266090896404055544744236580719984889587255566265592960711772289543124583241971908525131074440911966477875216430652840581613616717146701587348129064128943523085539840496952583888293652575292923133550423684312150033738221308026752242530775946117112139214853853426205293871887342007243443654344715990211113640817030098087637182261124572507872649520964952146021208834046084108200706090460861754103629811611063557813778862304228244485155846189967546716394942367449809826102703637025463594345654894717845910891045900075411060983465090042838295857914329977556091350400647242298711125396974544687067512072432533177242049569605410521869174671992488523658558192390826901985600932845203540238788972728416966389952564631020189456108903719414237488011390401011040954314167530449454219350700225344395963292194704817947701686341037303040018873990803778272569347818799326495389128218015674598613541689796506659947962531673418613749293539563780222802971773244668291135986589306241368135084329387874828796295698774951321149850216332431093941739674722925108398153998201831367141743625817691915446325030543676738058697214450072623091729554526164085438436775893382067507276047226571220380099592299940586312343758307951460718791356611647668215700079164647420126298425802201630784594734591733552645951985598356310826863017364840900065870545838473843616790041370977960539716948556254464929542582603680685861185163370830370696687088633867295087074790629097289450901132860194232771847358048689568277892169562461279170782200619672066330033718509843157487916898495655515992798591709947423985677873085126224509655108839972795909627131020380606275291520283676806110512436215977674315269083211093744148194568233237812103862120714994064364076178647665908211970982393640495271138064749486420397822575517357409469146712349123741757787335339130)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1034939117892725403454732066202765915050902900787866885784140753964556960923046711446749687984,1882543291191607365285828584394723817861166309338214373716233891659647534642606314,4209303225671085427207941599468,699390462220590831389848662355458166199098732561678607841432285433,10421730024124366889131837816411630191726442981455399497983,155295878970127387242292981585456050493194156912896,18957016469864102334522650774868575763357774082,85374812414501149772500085837941445743587839616835832073597189,10421730031066276653536518195229302606165892059474362282247,15421794634203095940995339436882357691377948075557253872288412200378958386105992458513,168830211693493176391761420719984488723,20771703219685092566575273360699668,20609315193464424705992795663773973,154930592921685084457694931156087130657507480187158,168831510064860571324122204309784244503,20609315177743814258525112983499032,168831510005401971557370172124621058329,20609315186207328373792411223994650,170161792775660274763591760633602715931,93547434880021655872470303656468110574224628166940,1034939117892495671950568708346365542440404209285514200872360636694454276399844305751779684829,69453588510922484829982258874546218380743557810049869467852173926918138083978511002179361749778674172,69453588510931437255351319295133435049329932653911079170565188458293662438512792513287996776665690621,312791155337374585709117361956839191860016163885133439062815953523032565902584917549465080454921604108228846472507903]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 330655288584445622130590836450159872850770056066866328910300516424006338602299372708770375377135552271450612728880986041329342115198964109406524324882137851192065606641675263629102144125813335300869183677558935270468171255589417904029814323248797953617551423919185041331835871533000002040519317302787168947075959160862827321164268219148757268731279658101496030641095399593804562466194760605070532723126363133688157956154932758881981840488832555921718101026006550441553290578578158884611719009814652402179256011811982171191389408087841812047664132265491070387072110912034215959219070851287153029864276887666014233183158166706222776569980908376449388114747825181890736356491463307856161302376232291567310027638270202372713881132289678590719991000353653125767280883171988199038067172444884411144828268453611181091997580438466532372913790840211763357930050759242323009792850024411849564835931908280472011383348615913264207476664443707831469658914271237092091030644512619058913598297741594250636779538950761943630004130469510973995440113476568310058479096207389405104757750174572354812254795539184805919227528938426179088728051886058530976513137097686151349954755666828469952263282691219659434425685786290053205688568950341509206930056160898552712966230953486326308045364207444155629142379370151704143806081994074026066486260271190957501580014521516831187909661991712131149457322402046749467891335719676015806264068808595193858989318956197490721610499979778603708119691418336393384543831125845824422511910877144202949352010381983110229124287575298724324383349595103981099061106735561960619168271561613574819304502820688635810244155201387437646343249797331206167558635428884110459321262387207007062076322274830709873015187584972036349168093575814361091801104363357181829966966442871770259032338161535887624586810701438413963056829752256335702242192509596995751775645174705546202001825948438247633322514985761700884360629822532652290228983722759764661447864164660063112570232785375299194155857908480016773434088794784613928693472247594213883495256268836224534574390871961744617725739033172835164604720695668563549617851243298697369096113452994481786806480035423408175942645014028031120409277131815408987117081902089857614186022454352244093554474121244750997250658561553841142243476865945879126108689063167201082157927548031765880715334530038277154891195612302937784624289546505236896517013375146784690378435911416443421307046852441647453261786261986005100806324314721310602049869274567387193542252915295351235394848183276510435811030746656182026956189994699153858665413494505718106288736483706650975728409606546655144703192276212760952750411481295891164316503912868307114935724412625741427817162681902480732559311880018712390393194637007108677104544736516806391339284873197703031523936921465634136894768674509354833200463021375070932743584820775092334)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1034939117892421555965874476351532613944166270048169336730676227350221020582598144174963405403,1383027848580842324717843743564666657583710,8478221253775810211834877843644218145670157794666879781563133356725300590638768527252939727811167,1383022529072245182726847133567362114237025,6228756366128245920446139785361493502805775870329134527074,69453588510927458669460041001333597367294044400135342662906230770751896577156649536355375136934834787,29856974738307891825163979291406948,2613537408164580138876085439894966060855912,168831509936086993531975224613552534122,6228795286648624836900211459309915713614351155092134965868,350923655655844257118882007346565788269,5716114299781169623751684584115134191949636962391884879809895755199088,11330090843869107434474362478423363655269003893,154930503691471067157660043812303815550217762386553,15421794621538114893373914949044854660710440845968324599348099801894145912943730078385,168830211624144354642604360591120806578,303082807343622610384487195272924115638,168823639380556299970540613720418300601,20609265654096875280908301063566010,1287149617869262490963335475138426818788202290129318588,168828264235518993232351113134415590078,2744207168643302649345958025724091791454912,40891873363221060489695656701375170,5716180110321294854817857713842271173492903962301016385874082201875148,1640341948661168004517739053975832604807902216996205261,126335341539602240718490546537434745194677965926595598923531249238591956338709320008053454,20609037816302606725262097200198351,307092100792492549575291600,20609394367218046000085551873405650,9024094097795024521508632272127901807183138664301738898136,6228744400449188668678490080997110641780798014736369627865,38875111194258287791270733774806697282744855246268672824019323359420592869,307098003750571934491095783,183036322817196070277884828032766323309874893873710400923257781430752114723857524259402477,168831510045053534237781386019452433136,6228735414039702567288263843658584470224413556830204605169,307102727702416443855614706,168822341306391234731048953297972802291,18243392621514684152851662390783488665237992183,229801874760579128464057144975998966177741142998875442350210122196542950879993,51026192809722905915325912894420322051022770037928708023530235,11330090847189581027897614749227839473499517692,154208865999145605657357600560555242238,168831104169051469424898475055798170368,168831509421055581484638073373077025543,6228813244119153518723571763792069954642533452227322688265,15421794629680298779451926279204321485340253126601872515970984192010498875447413453580,20608661482529335803984065707127567,37078760484187058052609312118747921,20608651564503092277189233121604371,168823639380556299970306422137990263573,39668018843020270697331849032564384362063376210910636568087725774769149169449957654993050546895276696048986207541971023672090,1236025866070996908503142139156776078291740,126335341643391758304120813878999524646008963798830235441650840590143859050116239453172509,307092100936607737651147554,8165896549966855137409512398095473835904171112937800413990,1034939119167624116866495701891855272470826677593372925546411919617770237666196635892351873841,1496454774608204464511978438566686694120560096914635101026192076157746,2308644409350183932034450496886670034744115,168825992566009960175287835356764058420,546358536844792538342469050834305037656180153452202269999045391163,8165896549236059706357981996229056204244848769788258890568,3424120585413776977875104329819375680580568540384110373728837727007646,22342574802070535367730189393708019746812524542307971612026119239533481359002449327049,12282960395663125395327340684951276188968098245263516792985364350958107836043950643882905479263180,244598073593291026909124502534167770061,1272183841682895099308413577713369354876445623978472398,100622011561272324331346937325254146141258846155502345237489589521649732456112911084743744017381045240,418007978131853442282995588408558821933161587303243530493260575739,22342574733317436230106007390974524366203562620100749370605768383472073862820437308413,33717566705289525056351072551018865160863761561397430062059878263930542189697815030797737329304825201726159963494162956170239]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 125135890182302648746803037745893973655202423694931803378822150148800801850380734895362289232015880383726357420624159107628225571049486074579509352748438295232654935002865565697529076188847922416353751202344392872150417872512606367503370626415580941914085635418858881684601305179277977333617754800233680280995604148630673946601036490145816478338894419177511959819752343471581948410057722055458570569040656249345738104762652632125556278924275816402725282782981210472698802191054101509210641456269149621134316879319161890544733112338903646570319055768837211861781648874203939434526345382347988406905241252623789460193157256205588422752103651151021118085113589935227486057248752764609691164584001429897228843549525685299464508954225739556382199896928264306837061992515116860550543776980278347026631898606204279086660236460253563407884392953339108185772003569547645106038558434763050037557126095946774768557664424241865369969954184336392279496110105786110260411540176487579349155918816032813088755654959492149808224343967382895245217993501012701602458991755826928322296150089891096804195646950549858281169311885648651876340622006003860933394428196179523597841811479886322737876276897298972653337812802229295553877002045042803745165972367990063760844350368786262314084403974006616448635910230994826675530486578009469206446696483715575002727806929218465899019737573489045699757699894437451807251741272682275796341348028944788857278424421591411016314167631523068071211555680429881624225863899149290929336152184566751240179338837553935537930845380966373987796340479083859259336231341570021133622793875692290805722013076590832151826821461800830326559060849185746368750530049940767435754180448130247876889949585314040259347131722518603643823031374383764423506250636363776362127027784163000663650948801963705717390967279076548776228103493331964782447650687257763167750374056693735692735904589565383426246671700637725691911174976589762774547070489429169945857244717458133022012755234006982704990803639637338036616446250516169024482412552734441661007856265052593716473035015567900813776289130282408322376525458993763075382367592066745663800789699854150929801808058968778283101776377966220512801024006737397599860893873493642967636726726346096531513172952019884927516125614134849892910615982476007679128479750208514507281313625560836704760671084187250792876655744968704303714856109162254105761244403492173445681725833751530493591926329440126941406828271296672307890002963932635503679945474103504906617611639790272825792085403385698503416831745384789086543269300078489266054693548747137824466434839123743364246032382723887905945605067401645724022689078509624463825998429269774925611687970662743597956516846972500773210472359558483195691900020467810307768380116942992616833968503027653657324148345791809571697826930620246911810588067208941463186842203768496910535492512148583743796573714463118898625965119631921665879917165991209744614377552579576027125314215476268148846684744830335004199085976495882755165524983952767565095820159752121273603673747719296026434730477213)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [126335341539602240718490536664005127264067591890059300521863404140554338530237560156959845,20608176147166398825813442111779943,658902057888150384533255272,204721720061820354197479971713188017261,34401264526974030852446775298765936,34400779250851853524535127854822514,289792312118927966442016456561235997811,289792312475454695394662446327171527796,184525911754837131632438880769922112273115837117557,3644650234838350151290476475510,289792312425955232286144716545143223417,2373978618768996257964595839779863931794554,1383066398788888328420723273426623975109756,3486185447329408454871158371454,1511698383896711921135050683905439297400284497585648767,760343678471643379795930644977852483462354737767658624,334986064332209545545263469787697001603,4753961791487842728443412231300,92811777282111549949565774252816710723165374264457,51023814152115904010667080391894657822656713497927538136167565,87588128303335901050566591418811710138170835687099390977913998,1882543289093301236210370621486637650070871017647197027772363938011256879281747087,22343301125146004672593362796968545325912462631068164175202365897308607738982365770898,168828832172703294487136481702536819859,552516585762063017159111828,5229161496000262736144474485909,121681340772450859939425904542103072514621241210006,12383833160881864112389495598183455256401461526604933248152,12383324316431857068828595942146106920911451825077453337753,3231292258848390507895852251742712971709113650496070581511290587410184700498982042,18174940631905824331300416838349983,81961393155574280175441332177636837598460621693520604790797484,168832077338418328654621319349241558307,2308644403995627799088851872349776977868103,15421794621533476650206364338867813386727000963150646225109467680359941584444673078600,307103758846492568337298761,307103908005771600743118154,307100366230909448509207883,307099185567231137059976524,307103908294037161266918733,307100366086776668247307598,303084592264986327826538107197114824015,303084592264996000708870578924295566672,303084592264996000708834550127276602705,307100366086734873920550227,307102727269976308743157077,307098003408192809157801303,307090625052979846950892888,307101545957803853093287257,303084592264995999233095024230512473434,303084592106530002798009432010026923355,307100366339140975101162844,307103908150027526307329373,307103908005903542138451294,307100366231041389904541023,307101546822626922943755616,307101547074766929425347937,307101547038738132406383970,36835133924361464053129043805451619,307101251350306426884207973,307100070758723105753347430,307100956166387856560108903,18198791131117866374701116956207103027618526568,168825992526374118252790113683645150570,92814007607103154983282251256652946977576918168939,760349891013496713360023312976620463778192585855874412,2482868979834847237802788119908331657901422,18912414990098512225685077558886995091074069871,303084592264995998936866233137473271153,92815613549351459591379160254450576494909769364850,760341120219373510069217230498685837326697421844460915,92815791955315706616874436582108225527774368478580,18912414990099242362715411635385197099650135413,168831023108737699674547224665827718518,18198791132447094390303954823377439051253298551,168828832142987897545842977010933577080,154930503598887011909383622413499106737822228559225,11419364609373667671807382852633914796739409274,1269190685482213077301646800249313104776581159458452859,18912414990098512195969680175105819810527982972,18198791139093964545858441673155173914673689981,307098594983131015152940414,307096232646968075723486591,307100956166372449975547264,303084592264992373931411735036771448193,20608641670656545734298903735973250,307098003750571933954225539,168831510064860567634719243004830561668,2482868980565172449537176612690996924528005,303084592264995999232014138316289226118,2482868981214140222537915365348011185288583,2482868979834837267786683655390928295966089,20609315177739682115700449467446666,18912414964178566278163820948971760886094247307,2482868979834817512734735759665357153121677,2744207168643302652971260015324030889637262,168830779789156774627119493291257902479,126335341539602241601968011983997669802639678682191760994380557366382595759339656236348816,168831104119526616954788625499365324177,154930503386550150499019023292697871869258765710738,1643335102943920579979306351950993266634736037773194643,154930503598887012071682516948090729995470359508372,2482868979834817480091376960334621204297110,13757044946469004767318260172465185621600560725304824575384,2515775864486130992973093287321,307101545957779662226863514,1383073042332699011855013715738118554138011,18957016480498169937305225302753174306293036445,92815479592407180465307966222453784443116063274398,1882543288761976899238003633289323303461368445714290928792561009370956599308432799,372204448214187183493388151736771032480,168830374032016304810516399943858795937,20121418122510461446139063028954530,154930503598887012720719624264944183561782400660899,760349891013496713358724892109760946943967327053690276,3424311484634303929537455319081924012344320744707715144845874754401702,18912414990098268836769833739202195694248277415,10397210095470824812480716236182840180040893144152516343208,307099185567231137059976617,154930503598886347457684624492810609238554394768810,303084592264994783665528786738798146988,51025972208194734856781300608629099169747851609415798008067501,11206367741048326274792488689850569164447438835034342307246,1383067728422512464516273895017661744821679,1383045792915356880874062059966159030597040,2482868979834847223295678464676766119376305,2482868978536693780494587172627104613545395,13462201163316374383738492896858586757819609701578172806581,168826154864885156086120146227679475127,2744205839009628965421115706001850605254072,6228756366127219933711201345133906197217377550692398937529,79951396386403472490944226554652739167938233613332080989681082,154930503691443151260179886554848502459995348284859,154930503598886347295385714236870668697498641774012,168828832142944374149616894395927508413,303084592264995991410576636665466729919,1383074372939898630477715260224988843881920,19180023906560852646035711883792270703109551553,1269190685482305628123923314470791233865368424927475138,155295879008241008532092256566765995819976450389444,307100366086734872308102597,6228756357357719471547361206120744028189107367625758356935,168829724965156104426879510251126044105,334986064332204703348731037951069533642,168831510005392297198829758357449225675,51025579832455724475451103725972665362367073450681240436356556,18243392618190965086657091018790515512216925645,1439800539547063358948660137107611612725511119159440846,92816460966766009902797155265271418958919538062799,6228756366127175332220804283867816085152158083179944097232,2744205839009490293164173691560367239738833,2482868979834847171306555216575358459721171,6228756369051293644142536976059769426821260764412969760212,1383074375049269231675340623546960350295509,168831509440867460177665870923567478231,699390461632070633675904563486379282900727487761301043934042109400,1034939117892421555965874557234665432634801896870671146390874455714723253390712402076290364889,6228756366127175332220804283838099472496661159132023764443,303084592265006881778162103817177675228,168825992565977314897865096925579097565,51026192782777564354331099266401741790598375640643674745877982,11330090811963416408168884299050124468001453535,28051986665109355109028191241495976379054579171502735850592188327063205344,168830779789147101301038343080007448033,2613537408164580138869001782024896369866210,168830211346840947777983261080751191523,154930503691471066508424861251099752932463328114148,11330090811298802410269168822210976347067004389,1034939119167624096059000333703184116714184812708007641420720444008934020137606359082671912422,4842287456423372887857891727607957075447189457156818412339226356631101154097535944621210329162177214609561553917525997032,1272183841682895076711213041666322306817928355667949033,467948730075934644745699345870268526993183052680979670468588042560256637133319866216735060841940109413412435134625271,2816396540558509954065323640777895984908536655477525606731488141443402452099511807]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 795818034498680672878375740568507407071831621982846231478446020559302423821790651269863371922665522493814872218909221198522642025657449495919992982270421988266262237689996194191201706150754509829674263838106712506258375840361076516193915823794579381029693681709109898855006470852672761190181582099102116822774911076669697848343612766374911476199403706278986980786659864871794470747470194641336402953715047988058019302246304702208611370774090094326282613018447321041495752007234702631511820667509938681982759927646038319026094311890355999580030338182463081659580549168544230127833349056932504607278915055736351586968693048141821582442748141143392999254043161214503060783877569769269476912355166487598397910621034287574079678996362342450749704301376200535919668860177563700277225693893828444239368449082037530936418636558955690679666169692861087582616889813751421283943578038540517729536103332178125380687898800351091959345118785614729038105806344235652768457350087654956247495056876028442213845741641473439718829538165292673431730445408204764865322049370038635649407928134122180970414024942645590623790778669550695558825197014002756980296711353382648070139451070081696240940404239497313765888366148709313673716640468598944857883107361684832162857429553916914307035337751694569775214886956439685584412424096422810061903698388368798345055635289984674887632952009029396630676789526440404687883096548811590876303037933701460573671122921666165632618914740182042699516335121645469432810368532781801806426647487106032555728057567013386300563987719516971084609594369287061994630113568738153677006832985779214807229589578656378822922619814837344820326118392870587688086749787671252144669283198585150599869057128821909239628177752258008251437607871103340886400805553589766984432583563104227897751088760973328929800310405994485388651306061957161464377897462206147138621358375358772913866957407228510126611428161010228406320026822464239866120668913221558709615348242011517125273421686600916427344821241592738402106226864143238348415660689832244083602553487023170122181540919576224096169157530078114473942296186351375859984285860773089294173490442135369916404687291355445592835836924895035802060957955328270038607166486975835863473788346129207436658440435539484760921677538072457225660919865768405975467369627955232789802779869792441236620036686548077889555048608945206848595833377142370358887316913617204380216661902200749646996035427540726400630357915051228737659414252585728506050783971774380311489082258948324045677097482351816032051989914670823648051845323737891829932063583504967441594806006940480577164685221733067447715517794156745480895802631776927018256338929844537126626563955120662834945255245644052576336002343091120961329883267368148498454529725019102381905852791945423850196631215056506588425235055513790789260974128871053402077593261471160325379911346396253308744513227558224615863346329792226285004751439111728146030379157121022756821650900672893934571461020852196377447657305399750099822751756888360084726842171980007841556171185751367755280951994068507322721993459657418507040958694142855813439093704644591072962375900615918382090368623331004291074810723836328404377061237354993651266675420190256570955309202667496662509858292588091158455040818931070406784129288404778628574592876991615821327571320695505402462946848446092932960091533975760383634239745508570045144629393300120610350522829047956026884185429721842736626422527878784125229893322247894956509211805532326044994767951169173724409302673112152675990904362588386677907103097789575522499691602510805909939428705962649965535220475253596626236)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [20608720898814042448316414730450441,28052081005175229034246486114265694617284252568581225310417162280072656396,1511636269095685677346429379576434989287503370250368527,760344409400944228756272468226596192472861278258771472,412537369732824628288662794297748216636588804423507227873036751957583244572179,760352445920338963442325997087435143366164460246152731,252573927910077325621873025060521293343,126334430913590675672704379657757654964536183393787426169606677650962303516503460788057636,6228756357357764094821811276238583935963532025292877411878,92814007607106478377819992274142783353838402778663,28051636129847491383481211060022419734668796498814373906745542545727043113,11794846019970256676689989621489445283880035868673263318572,20608641670656545734404469738714670,307103758846492565115549232,1034939118742665275884622099439551824939834019176126659615019710752680980778765919892344518195,33103121022758153324481315750983220,18418250380649432011517205115319863,51026438131742700660027616216636561298255953548076482373236280,1034939117892421556870942074017052903365561792026081360379961676588997594815365972225261942330,20609027921241969256384516249269825,40640906610488253357393717621149303620918116690202214900201449312649066051,18912414990099242441948410590797756158274975300,92811286654792251617672119983961315176752164746821,184525911754837796165307134813251882480856972146247,51023372739532473865757276041009647714243669203162716218439241,417983469482226075550201845155047552911757844975686711949511472716,3424120585413776923993557555670200169912868937488245454108188267886158,824295518709942892360828547993574734762961137014591234025812586733674156561860156436734896767663194879567,303084592433331661779095182793658086994,36602664190514779174484,155295878904773898906176487473506244418119270151765,22525135712263962145182320453361939217178179159,760346233646170813457072703054632111470626935273436763,229788842524354112657889026748691082361635903212483225561700909176194592781924,760348427682942349274496112715949005097481911064082022,418005969655604233582655292848874961934454043221506812801145124464,20609394367218045963953400222004849,760352083176548252512799560243500566194492263231665783,168830211544928281977120254004649932410,1269190686240438413387073989169069589594721920521614979,6228756366127175343112499211753654007357447494397151688324,1882473621428536139413108649041955881002577233543885239080236871768074998782211718,332941131668478320130557852629367947551556797223447367498188716385373408835210,166630143672203430844771119519741200805111403918987,10348711020580945146616920035638465188976670351,2308629782568823608051042810886903964120721,751348862987041397653464590033461295030968032300447378,3142363935087154218943617665819018114488183166046413043148551526428941258966972060,11463966104427651797764514131576643437240792737,36601799290461128537763,1882543288761410723902144084334449876309437468730016905561804815422146125288814245,63734712477582173367293958939554444769973519887653176253267797107608550474767243037350672309197831261123954980524,10397216089819968660355244709290938632220255281274177205941,20608869456459034800975787573262013,154930503598886347295385714238346408166220801259199,10397210086700209264056955290556200548154030701968517248705,10397210095470289523812566883687024732561542812911951951554,418008179195474952435527779917836707522830129237626330148204459724,184525911754837796814344242128924744426451601995471,28052081036440820180390225000072595336141519859735653277044563601607374557,3142363934092790435260395980905132508027216706393108482910732654648376063454361348,1882543288761410723902144084334449876309437463412049969719240470565430844666787605,11330047282404685499289275675500094249849370428,229800549220744749709885478091530205614971791043008041012226224075230438078339,126335341539639331476407722925142323575699323992385307593245268539402374799926272412727179,11330047245847427030842695106339222546674005911,8478221253777267213504047140366524609482452053753143709385274700115489584915247339855533960181730,1034939117892421556870942074007179473747631181652044824082889236838719676213291716323213162469,126335341539602240718490536664005127264067591890173650019224898661840421269176113824905198,37683902614077916524385639320460405660793670270384078688813074633291959285551704969698122531497059324461837901718690388588543]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 3084391936262105912711277804062917244499200096511343636139640962603818719465824082815398342854556498974989885395665161913629484830929228885312663082852372064178800576414743633257989416424675065190491486126136582957524917389686131895899116427590494109315069301706529518537809520715077563640796533331054773129638329781060779232840606156827271946826375949630023369776068808689203882826147224587121820236627969964028996708019090638503655962910280483932853373997957550431512790995817826367618463879151183857417221421954790474435916687956783609996660435719081979349510916006511585099920015287820504070781069499958354850417580975919874020226123975132754387731099926681254618720672172959560529407151707355916134590964531535151348852396524384746568414482696127546344528648559290518736573169221563836721950521033149968978424223436884037478329740287555909008702360745962349761379728768585313765075420285717768374064708967682281580788903864183189348051838452022679286508528813261898888887435948371374288612764874208479736045854137739710825809720384546299255327090234886381260455996767344782026954589780167082669014496902798035770460991584751358332538811720905735316709335992495277744037524682770915784924631916597151953790412453588996300122876424530942163326133143274717651492207995634105250847666117996994997851014264147350912749456353052316552384373344700390576729265700128483021586287477769432311264204152530138033490027917432178340218166411108429954164936976535390162904023565034615707830507761880984261835708750714819434412152291306535040780330935839250930519562706175780388856075453557922830684491526636085358999409381217235519059858806075478872869490469358277224341838595293358133409610161344934215531490387792944369788986950958256897588063702385573216916931417824537653522748506229694193973473038123570836303521698309793620600130836400361443401533139893647254934162599003172787780375780963221654711975862098202911158637896918020645295368005352392489416788026518762785755360919743559263850766547997069876438444262715498976275034685323869934796797860247708027480214745961896238615505541906653275675109669430314005702218468292453492287177090535162590944671220812095876237904640691822283969637871087707202096274271937066772287410202270405372742584616244798634217816528281153869935949754445944070369988823423691929524719874389801406935208325174620286811039361724287188550479087076049217842299452898388982104521177029025142765872572960649653067389629534276587594488761483577865874271635065031426169001541425475880415991889570093183545468072857544357894743689829666868556120551692604561787256849597475828830206757694721192907990707863130089481262004143304085760266270928826599371084873902776704564938096358189468517148675305576234111629054691118233871651797308027488705356101351663076565785780991846331184791169687503947962407986700516070622977340410092521647993393490426753411270894360127828946199348974177580086796764159068276209569514077031803452552734674103861578441699594198276302868883510119233582120239031070142340441546389127599789669847983529556578951606499711486790770682325977515331030303873096175208601)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1882543288761410723902144084334449876309448359758545416567108599523807492791449764,69453588531314729244169038866080508243838751183885033386038494267223494925738242928344013187923949770,3142363935970577751334818748386234709974694681299530013334377571951710401130150147,126335341539639331476407722925142323575699323903165979286750633501860640559198821452724620,92815747337474473220713628214636851968460063160722,8478221264718500135172606233441717768181607712953106119217453147404413440601926055590998640277994,760352445920338945495151568776822058010130832586979822,287035627344426024246390798010371997138461282239300614592866445085996874675857512652818389765330036728727663695319990477252573695]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2256153083629360172409692626426703079460158789873753140623775843890119337602943082833954532366716102824696042858525049078555274867905253742790735337735419217044638964329991293800527082914944964121752647350895560905318902822848903366573332189704639216632734813626545356754667533184417006895567525563858122579929786940939900715480951902627278400926517371506531776585437653215007474838328538244892361780951324830531054445654526044713845734544602182088953894177847670614088522956871721109340285017605400848949363451930687351369608711090955563593824197962012008037563557267630715978408920392393770358210356633400050624015398020884722197680686929694836026918727763964921351452982895590383310018171344887732904852886528704557358893001473642325938181689936804596188331891376397068894871800604170065752020216930583172939362024163263608377099757485682682259371511992937261322224784565110190609973504039305447839743286338594838971473054600641457279411127212316630555710857021179483432205549648464064394982259689877340654809932630681544386468399056966387886845585821239938786562721432314043975566064404353758708422863950787570523637687168017854833573980636075408482082249935682158349433480853572201977795496055253170931096046301848459745269399496171257701002696484347262386113047152769472011750494729702212211093878504035879403688582726265521213070025177928860978429454544655468321579210752651268275904546929457787089135786663826801811284301050604276629329412702929035307283542466969384018860983907394033983060842635072859005177243021658889953181096239090631678022154226356442636476856670277060907026092413485736772340651715607110567426106486534910397321234905917771489108646596655423764107067980480952981201043853143361629591304749570676374793484650286285150125781205542815764872025489717587221831155638332973596653204133895126135466116562902549416936299356534294877585150534522201481876991969072309790556416852040249783370393080565673663533586962601689554371236877112690204866228999246170011738840195668315279879225338307758313306935402071722868626636632235522380850601677890992381893288247142593680287034994187782033338616298538334964194478625701710595405005081808268189983863627437630444728808162922040483559850946242197807139544130621823154277890613285118613705950514715172888740314694827383450418329382361503257921359476947198101384950030102764670147840089017136970060427041316533769367773820002700539566942253873004962360514153453372218488130171925374386232722417583887318825804298030884173209803870744398095593243683883923847866619228329756889255829851030265430541329241715549054878861230719769222061128797254887880203080425986599149056534847036436551980057570617921869297313783121684127561407631273128756463864598865444022917541555066780295069709483681988927151129277687932475208609389907476911915477716075528285795228061475042917)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [418004764280500381336093908200534409747267718462927003368177547806,1882543288761410723902144084334449876309437468728961952858903962180659085788166767,1882543289424571508476564907522854533255049908780270987642796921369568827408497429,1308101700703145711252045724368338447543964971107990427,1882472721551806647976153018229163892850474557594772423082839283821505317322210204,9024094069294449150333180713931399644315672094128996760542,1882543288761963419264670057969425969953824935898954070597806001215244846508391407,1034939118196289687941519412596247077245385311499191614129582024727176636876349132959666781170,11330041810637965795121967615530205968587832307,94533553989750128205143227775177390448872679590639645365291458505998363155310616970555783770708242876578604859185244365209581501981462215679]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 566104319756036545205476722211713795865229502767009997603971937392373809255530588024204694628178589613825160327771100907430559509832699494408766667837118832981451717876052067974814654565889344874071708360687762418095223809688046779986937744607489048714217944769578203938081413042308757362858239161162670924260069155938542709448551268754443218392168407404935822442268704801979493558487535946860743292420725761709198571756458644966882418671740874419990859431680071002396579101131091198200574389731592572316442831225998293763280400860289515969614420049596041822458078499826085856996537929586957433731205542285278264438489927478564599970708228083323563708020623645823752924006291256546771766507040873827934630326468614459356140773544610092542117600891184379697996725963827885443937442007450642728363232077472282024710668352490561209954757423208737832867922437550201121440994495726100511654200079238796060262030995381168703017767457758590257450842313057273810609627159579935109611665444595132460214723519107308611770583410762462545688624483685084163225979851606785440326313218595919949925081628863557040097776046359425041475790145724785179273556449287507172157118159313722644370835262297209859630991686094082810962586891845370745286547345443789374481047203554480087090666450869930365484867582157958583991347322952282932189188302700962968961684053973993425146543641346433301851896735671666106868878831225073741555112522454908423404923464245645748394560132574442878409818679246464283330482523075093783609990224226442405947355702537113372889246716969320579063600632472552492483552802611500767064217530583777156981482156545618211263089456192931517557694549825338234623929100488007348166256041139623737412609599798644156898653151640901258110682364301452732648431519915237900404400200296411869383364147051427167727402820011209648858665862406064310505159928423552731482290481241367917823443882281718312692658705060943052295921216849280674771935098043529812989636771228809204561589893760005646369397404959244916324901304271505337663448163642902210008092985219568227765563561165773357997614422348916549510213274373555607989906614168667963310680933667659670705209848736165455884565781206573039258281044884000174558954354187980812561922386253754392945242817262990651824631650288994359038160129386638928605138147287563216124627881641047368009720354716080404528577564482503321348101261112523766375731342464756594107667888426955828982226152225063817950860617663543448746181989983883625913936416767102593165900374736255300635603758068378247379043585292721589179219186957171158068885151962785686500637359431460725590916265225977886974093002278079066238177907157103004589159631981845281797846408213894709774117640607983224460154887808899040113241113658931042878265643940016567900334972236327264715016)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [229802647553883145007585947794732650916679376802963553165438410865153899871383,307101545957779662226865331,126335341643391761948242884984417204411560059081099669018924444283717446532828817860443526,229802647553883145007585947794732650916679376802963528986183914602649654246885,229802647553897956557372515592371984584037185279318344270369396674717368303078,418003156557719627276071866571664541991362259900467806758880460279,3424323003968840426748563008915004426679882317055555691911914252189183]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 8935309967049190158522126417477301362848426897235463399771623399216076625135285974600593434507410400140574271580697338334753363042973388904709439381107097740316744490111392346631678686309391399810900371365266420686143254962610587781553763022640970891851132789919762388862005307044721158207439607461257375754576706963013006563209571280351616556036232882147171011859933965361461035230882952694252640682757351230059245162951122924309245788133127081760546675989053701193604016464375046224480368085660305803647343133222533893878248993933685803635736031309045772388137209154339017933001759533530988538011014850616530387851717404427945004455012764441878588101522122948594168990956161291090350391103381552448755588671062219922072953218685028264134795868017380817711528403292646861779241447875007870880075387524902462106243037748395697480313429051293680631474783859395560867136960731079483999480989711531132365898416295934218240525667207637800032448797304314883732164526835632501169526237846083870713220146461272240519940255362477674586893102367351937085960311599938581327384484814483634500823808438024653240824277546328658472261491454660647835619667217825720890604548940877475924039859093912767795139203480491102678541539440328391319106374893364310135016862521101378430324576385833119877226087604005616480025769684701701495965666549730767807356137116963794187025923309579057804552772924225500378594643026182478770680132164324444337169881290704666416228820239458629231972915488545717904213563036022681656386108996273629331129790013300559840550214655587815307856415767739292359407357695989461822837632198305159753738640282196221863955921532839300034907762972598808184282587462872386653140812438135199834745082380938325821289018941003301727720442804720621207311682654904855370949489017143262345249071096628604833695169608591408769833757676284418147615263424529469504106524776841679492870407996698812141626913848319198770545099235862874364555290586195356769036135261229993210658051644848056395188957450059930241487644097119975477979348419459429680375736962507192573672136927490866143309333946136000145305098074655804272548714746307285924965264095610330759024790246939895041625554728124899119890028987862896609377858508067587433527602192297592121440623839892891214698540419386511005594512716721196004999579095460599492292492829245275724670208992514741383628173478248464855324059693667675098057505595931331886773593547747196676812630274174580047842731766268566002448224742501862724728878127844411856079721341980980829488410296444179695854742743802895601575780184223801101591776048345930491947361115248770721526818185446878655563966602421821609025422193926890472865613406953577482273139702783896977773533709015845678087636625778995609170960479853223576998943890087201884110103542108316854339071655888319153936)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [28052081000229876099558831517911700551352462988643008909446278638018346969]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 474 s23 15872 (Replay.Compact.unpack 474 15872 118980551285027702126005594845181890323435683714663977299380928892187425704979531762203247636298171364953027570136377883990056835828658283150969565224936865615654812331922773045808749743063520613816378295756869133359479871330158986603813966084779767414942800442808121416530714574034984047890345347529867447272637287045686137676618358617121081880103654891691831315666082851749684014438288627954313757178861618089914619895391824146572221830507097678169534142704266761938138744816007928602642983392750150961180754055753750555324178634961908111233259363429528993535067357035825030871605538754345908635527025307755913582966378008068174071254602650913005849043353264699300508840800950851859788092810572268660627832214995075559757390033944068186450283893829943411288932909946045907186001600496861914617561215489880363157274481982421143322599825488051929743604994219117765388538721650911578953881799144888149175520786496871551894488702965713147038791621830647120761276810051363542474016164792025698186633174273206681765463168710320952834053352484063667570088445162683970451838800970606667063188877857860909995376732473583633083776684364482472304949723860098438273737736340166123118583839947466601677864650599463513818653611019202902107223680394148811753943648182257076314710849836677192157328229432304188899401656598219823466226598774017064881936363517704005153010075274010698570916613389119194925364608491761704101066367870054502915454642902987686451912396167827972953306998591661479014467641294659325862843654411195170135799278615665665886126601988805300258614185353255973618726297230663423173619260412104653869347064636304982777794281591831416093872231506589915802624330856643759113291643920633414840306307097171982570988314075375686166501275523576948199412457398269052198594602291146327123753295235446906756529342902453530139086511082690850153606266066638798971153945837896048561359529381154702202681438815464810996310846590410636869771816313601093104550941232793633508238823986580733353161413367785505775346028885370420574366078601446560090421389040126952575973596248977311755600816470992404346525670023786817686590262530050941014880957851479789308592103143151419178596353425345526124465142637510930754546662796864755091967153266103360124436537101530750164872156797051334976119424439901405263129963640740490195537020864063292246936569808945131624035022774282555696321375326267810034529047316938794143078158093986257288774021261146560244476993698487283901628203769128421625961152057542217145661976162281612283156365248248715296474285445218840601698768424794414245947907906539273521245288769788678570275964676798299015100968773764)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300096730576323863129461297144338728846588910342420427964424 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))) 16345
  rw [show get s24 16345 = 32566525313674753300096730576323863129461297144338728846588910342420427964424 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300096730576323863129461297144338728846588910342420427964424)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300096730576323863129461297144338728846588910342420427964424 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300096730576323863129461297144338728846588910342420427964424 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=72 ∨ z.val=99 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b49,b61,b63,b65,b76,b77,b84,b86,b91,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = false := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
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
    exact eq.mpr (j6.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j4.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b49 b61 b63 b65 b76 b77 b84 b86 b91 b113 b125 b127

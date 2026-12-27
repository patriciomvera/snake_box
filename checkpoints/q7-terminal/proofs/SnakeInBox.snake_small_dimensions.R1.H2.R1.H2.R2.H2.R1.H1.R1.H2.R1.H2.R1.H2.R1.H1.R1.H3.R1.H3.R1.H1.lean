import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (.fork (leaf 4399639) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))) (.fork (.fork (leaf 4276485) (leaf 8246941245443)) (.fork (leaf 21441080778755) (.fork (leaf 21441483431939) (leaf 21442020302851)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (leaf 40134925950983))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (leaf 40134925950981)))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 18143619719177) (leaf 57729259741193)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))) (.fork (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4260111) (leaf 4292879))) (.fork (.fork (leaf 4342031) (leaf 4374799)) (.fork (leaf 79716807745551) (.fork (leaf 44532435656713) (leaf 79716807745545)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 48933971894293)) (.fork (leaf 64327134912533) (leaf 4342037))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 48929945346057))) (.fork (.fork (leaf 48930482233353) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (leaf 4227353))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 18143888236565) (leaf 51129505521691))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4227357)) (.fork (leaf 18144022454287) (.fork (leaf 17044242358287) (leaf 52228882915351)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (.fork (leaf 713101823203226734181224775704) (leaf 4260129)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 4260135) (leaf 4358439))))) (.fork (.fork (.fork (leaf 4374823) (leaf 57728185999399)) (.fork (leaf 57727112241161) (leaf 57728185999369))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4227369) (leaf 4276521))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 58827026571307) (leaf 95111044505643)))) (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 96210556149799)) (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 61026049777679))))) (.fork (.fork (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4358447)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 757673105447744465411428859922) (leaf 4358451)) (.fork (leaf 4374835) (.fork (leaf 99509627953173) (leaf 99513654517813)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 30239992635415))) (.fork (.fork (leaf 65424633159703) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276902) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (leaf 35737953558569))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 31339638497305))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 772530199529286403885239795736) (leaf 4325689))) (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 33538661785629)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 12, 60, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244527) (leaf 69823350956091))) (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216672815))))) (.fork (.fork (.fork (leaf 70927023349823) (leaf 35738356228129)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 802244386511778662864833232900)) (.fork (leaf 48933972287557) (leaf 4227397))) (.fork (.fork (leaf 4243781) (leaf 4391237)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 807196751205662006868798095366)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523123271) (leaf 4260167)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 62129454063689) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953849358) (leaf 62129856716879))) (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843434513) (.fork (leaf 62127843385361) (leaf 831958574084535202057401466896)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 831958574674898568059919368264) (leaf 4227409)) (.fork (leaf 4260177) (leaf 4292945))) (.fork (.fork (leaf 4391249) (leaf 63227757764691)) (.fork (leaf 836910939368709853920291733522) (leaf 4243795)))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 66528305946709) (leaf 52232641470487)) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (.fork (leaf 68725718556701) (leaf 69825364418639)) (.fork (leaf 69825364418591) (.fork (leaf 4366867) (leaf 124801482793059))))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 876496006111077417330701516834) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328477483107) (.fork (leaf 64328209031237) (leaf 57731273482279)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 62129454243881)) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66528037642313)))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (leaf 62129722712109))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 62129856929839) (leaf 69826572574823)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 69826438094895)) (.fork (leaf 70927023743087) (.fork (leaf 70926084202601) (leaf 911196409186092209084383756336))))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 65428794531939)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64329148555347) (leaf 64329148555315)) (.fork (leaf 67627952005219) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159701) (leaf 64329148440629)) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528305913909) (leaf 68727329300533))) (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 921101138278652443468940214324) (.fork (leaf 4227445) (leaf 69827109511283)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 26, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 69826975260727))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 70927023808631) (.fork (leaf 66528306077785) (leaf 66528306077753))))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 4227449)) (.fork (leaf 4301323) (.fork (leaf 4358521) (leaf 69827377979507)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)) (.fork (leaf 4268551) (leaf 70927023824991))) (.fork (.fork (leaf 69827243728959) (leaf 69826975227967)) (.fork (leaf 69826975096895) (.fork (leaf 945862961526514563876414799934) (leaf 4235779)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808577) (leaf 70927023743041)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590849) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 74225961426947)) (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 108311090339971)) (.fork (leaf 960700713901814876047806603268) (leaf 4424069))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 109410601984131) (leaf 109411004637315)))) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4473223)) (.fork (leaf 110510650499207) (leaf 110510650499205))) (.fork (.fork (leaf 970605443289509498214958530568) (leaf 4424073)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998))) (.fork (.fork (leaf 131405532487823) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 88520417992841)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 79724190703633) (leaf 88520417992721)) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4538769)) (.fork (leaf 4571537) (leaf 117110136283269))) (.fork (.fork (leaf 1000319631452539333066965942292) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4473237)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522389) (leaf 87421711769627)) (.fork (leaf 102814874558491) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547))))) (.fork (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 122606352326811) (.fork (leaf 105014032031887) (leaf 106113677910161)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 1030033819615609697566438064160)) (.fork (leaf 1030033819615609698665949691936) (leaf 1030033818471898054197563752480))) (.fork (.fork (leaf 4424097) (leaf 4571553)) (.fork (leaf 124805644050563) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 1039938548413022026771641434148) (leaf 4424101)) (.fork (leaf 4473253) (.fork (leaf 4555173) (leaf 100617059360903)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 105015642808487)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4571563) (leaf 97318390292525))))) (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (leaf 105015105904783)))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 131403384971407)) (.fork (leaf 131404458745999) (leaf 131404458745903))) (.fork (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4456879) (leaf 4489647))) (.fork (.fork (leaf 4506031) (leaf 4555183)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 102816619585587)) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 101717107974323) (leaf 4473267)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)))) (.fork (.fork (.fork (leaf 4473269) (leaf 101717107957911)) (.fork (leaf 135802505322675) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 106115691389111) (leaf 136905775063223)) (.fork (leaf 4473271) (.fork (leaf 106115288719541) (leaf 136901614297269)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 136902151184565)) (.fork (leaf 1089462195056333739222426124344) (leaf 4555193))) (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 106115557187757) (.fork (leaf 103916399665325) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 106115691323553) (leaf 141300197744801)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141300197728417) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (leaf 4489665) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 117111747289221) (leaf 114912724066501))) (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 114912858284231)) (.fork (leaf 119311441666247) (leaf 119310502125765))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 119310502109321) (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4440523))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 113813078204559)) (.fork (leaf 131405532717199) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4538831) (leaf 114912858317001))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 132505178595473) (leaf 132505178579145)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 120410953392339))) (.fork (.fork (leaf 133605092925651) (leaf 121510330671189)) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 136905775325399) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 136903762043081))) (.fork (.fork (leaf 136903762026697) (leaf 1168683104938148213610415063128)) (.fork (leaf 4473305) (.fork (leaf 122610379350171) (leaf 121510733373595)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 138003407790235))) (.fork (.fork (leaf 121510733455565) (leaf 139103053766861)) (.fork (leaf 139103053717709) (.fork (leaf 139103053652125) (leaf 1178595087991454503742496538716))))) (.fork (.fork (.fork (leaf 4424157) (leaf 1183547452611514839356069363806)) (.fork (leaf 4456927) (leaf 4563499))) (.fork (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4506083)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (.fork (leaf 128108474425541) (leaf 125909316706469)) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 141303956250857)) (.fork (leaf 4424169) (leaf 4473321))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 131407411962027) (.fork (leaf 138004481728715) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 131407411798191)) (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742))) (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 4456943)) (.fork (leaf 4489711) (leaf 1228113899115946189564484649072)))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4489713) (.fork (leaf 4530727) (leaf 4588017)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576181) (.fork (leaf 134706483601589) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 141304224751861) (.fork (leaf 136905775538391) (leaf 136905775538359)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 4424185) (leaf 4497955)) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 141304224768221)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224522429) (leaf 1257824460501553204927940493436)) (.fork (leaf 4465183) (leaf 4522493))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))))) (.fork (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4489729)) (.fork (leaf 1089541) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 110, 94] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1400875) (leaf 1515577)) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1794139)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1925227) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 98416021889041) (leaf 99515533533201)) (.fork (leaf 137998441078801) (.fork (leaf 98418035154991) (leaf 99517546799151)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 24 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100617058443311) (leaf 138000856997941)) (.fork (leaf 138000991215671) (leaf 138003138699351))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11677319179) (leaf 15033171979)))) (.fork (.fork (.fork (leaf 15033524320) (leaf 123154966773776)) (.fork (leaf 15033589856) (leaf 123155503644696))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 123156980039726) (.fork (leaf 123157382692916) (leaf 105565330604086)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 22 26 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 47 0 (by decide)),(jointC h 7 0 47 0 (by decide))⟩,⟨(jointC h 8 1 47 0 (by decide)),(jointC h 11 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 47 0 (by decide)),(jointC h 16 1 47 0 (by decide))⟩,⟨(jointC h 22 0 47 0 (by decide)),⟨(jointC h 25 0 47 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 123158187999296)) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (.fork (leaf 123158724870216) (leaf 123158993305676)) (.fork (leaf 123159127523406) (.fork (leaf 123159530176596) (leaf 123159664394326))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 2236427))) (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2482187) (.fork (leaf 2629643) (leaf 3022859)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 47 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩,⟨(jointC h 32 0 47 0 (by decide)),(jointC h 32 1 47 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 47 0 (by decide)),(jointC h 37 0 47 0 (by decide))⟩,⟨(jointC h 38 0 47 0 (by decide)),⟨(jointC h 41 0 47 0 (by decide)),(jointC h 42 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 47 0 55 0 (by decide)),(jointC h 47 0 59 0 (by decide))⟩,⟨(jointC h 47 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3088395) (leaf 3285131)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 19932512272) (leaf 2301987)))) (.fork (.fork (.fork (leaf 2433059) (leaf 2482211)) (.fork (leaf 2629667) (leaf 3022883))) (.fork (.fork (leaf 3088419) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 25301532726) (leaf 28925411382)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236483) (leaf 2302019)) (.fork (leaf 2433091) (leaf 2482243))) (.fork (.fork (leaf 2629699) (leaf 3022915)) (.fork (leaf 3088451) (.fork (leaf 3530947) (leaf 3580099))))) (.fork (.fork (.fork (leaf 3776707) (leaf 28925558856)) (.fork (leaf 18322407502) (leaf 19933020238))) (.fork (.fork (leaf 18322554976) (leaf 18859425888)) (.fork (leaf 19127861344) (.fork (leaf 19933167712) (leaf 20335820896)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 7 0 (by decide)),(endpointC h 47 0 11 0 (by decide))⟩,⟨(endpointC h 47 0 13 0 (by decide)),⟨(endpointC h 47 0 19 0 (by decide)),(endpointC h 47 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738474080) (leaf 20872691808)) (.fork (leaf 21543780448) (leaf 22080651360))) (.fork (.fork (leaf 22483304544) (leaf 22885957728)) (.fork (leaf 24765005920) (leaf 25301876832)))) (.fork (.fork (.fork (leaf 25570312288) (leaf 25704530016)) (.fork (leaf 26912489568) (leaf 27717795936))) (.fork (.fork (leaf 28791537760) (leaf 28925755488)) (.fork (leaf 29328408672) (.fork (leaf 30133715040) (leaf 30670585952)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 25 0 (by decide)),(endpointC h 47 0 26 0 (by decide))⟩,⟨(endpointC h 47 0 31 0 (by decide)),(endpointC h 47 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 38 0 (by decide)),(endpointC h 47 0 41 0 (by decide))⟩,⟨(endpointC h 47 0 55 0 (by decide)),(endpointC h 47 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 61 0 (by decide)),(endpointC h 47 0 62 0 (by decide))⟩,⟨(endpointC h 47 0 7 1 (by decide)),(endpointC h 47 0 13 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 21 1 (by decide)),(endpointC h 47 0 22 1 (by decide))⟩,⟨(endpointC h 47 0 25 1 (by decide)),⟨(endpointC h 47 0 31 1 (by decide)),(endpointC h 47 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30939021408) (leaf 31073239136)) (.fork (leaf 31610110048) (leaf 32549634144))) (.fork (.fork (leaf 33354940512) (leaf 33891811424)) (.fork (leaf 34160246880) (.fork (leaf 46574649350) (leaf 7586487))))) (.fork (.fork (.fork (leaf 46708883464) (leaf 7881401)) (.fork (leaf 64700539577) (leaf 46843117578))) (.fork (.fork (leaf 8176315) (leaf 67116753595)) (.fork (leaf 67250987707) (.fork (leaf 8471527) (leaf 8487913)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 37 1 (by decide)),(endpointC h 47 0 38 1 (by decide))⟩,⟨(endpointC h 47 0 42 1 (by decide)),(endpointC h 47 0 49 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 55 1 (by decide)),(endpointC h 47 0 59 1 (by decide))⟩,⟨(endpointC h 47 0 61 1 (by decide)),⟨(missingC h 2 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 3 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 3 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 3 2 (by decide)),(missingC h 4 (by decide))⟩⟩,⟨⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 4 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 3 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 1 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 8504299) (leaf 8766475)) (.fork (leaf 8782861) (leaf 8799247))) (.fork (.fork (leaf 9061423) (leaf 9077809)) (.fork (leaf 9094195) (leaf 47380054034)))) (.fork (.fork (.fork (leaf 76781609667) (leaf 76915843779)) (.fork (leaf 77050077891) (leaf 9667705))) (.fork (.fork (leaf 9684091) (leaf 9700477)) (.fork (leaf 9962653) (.fork (leaf 9979039) (leaf 9995425)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 1 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 3 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 1 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 2 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide) (by decide)),(missingC h 8 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 2 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 3 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 4 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 2 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 2 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10257601) (leaf 10273987)) (.fork (leaf 10290373) (leaf 10552549))) (.fork (.fork (leaf 10568935) (leaf 10585321)) (.fork (leaf 10847497) (.fork (leaf 10863883) (leaf 10880269))))) (.fork (.fork (.fork (leaf 11142445) (leaf 11158831)) (.fork (leaf 11175217) (leaf 11437393))) (.fork (.fork (leaf 11453779) (leaf 11470165)) (.fork (leaf 48453926946) (.fork (leaf 96245555923) (leaf 96379790035)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 3 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 2 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 4 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 2 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 4 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 3 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 2 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 4 (by decide) (by decide))⟩,⟨(missingC h 16 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 3 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96514024147) (leaf 48588161060)) (.fork (leaf 98796004053) (leaf 98930238165))) (.fork (.fork (leaf 99064472277) (leaf 12355009)) (.fork (leaf 12371395) (leaf 12387781)))) (.fork (.fork (.fork (leaf 12649957) (leaf 12666343)) (.fork (leaf 12682729) (leaf 48990863402))) (.fork (.fork (leaf 106178880219) (leaf 106313114331)) (.fork (leaf 106447348443) (.fork (leaf 13256239) (leaf 13272625)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 5 (by decide)),(missingC h 17 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 4 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 6 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 4 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 6 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 5 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 6 (by decide) (by decide)),(missingC h 20 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 5 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 6 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 7 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 6 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13289011) (leaf 13551187)) (.fork (leaf 13567573) (leaf 13583959))) (.fork (.fork (leaf 13846135) (leaf 13862521)) (.fork (leaf 13878907) (.fork (leaf 14141083) (leaf 14157469))))) (.fork (.fork (.fork (leaf 14173855) (leaf 14436031)) (.fork (leaf 14452417) (leaf 14468803))) (.fork (.fork (leaf 14730979) (leaf 14747365)) (.fork (leaf 14763751) (.fork (leaf 15025927) (leaf 15042313)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 5 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 7 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 6 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 6 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 5 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 7 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 6 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 6 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 15058699) (leaf 50064736314)) (.fork (leaf 125642826475) (leaf 125777060587))) (.fork (.fork (leaf 125911294699) (leaf 15632209)) (.fork (leaf 15648595) (leaf 15664981)))) (.fork (.fork (.fork (leaf 50333204542) (leaf 130609488623)) (.fork (leaf 130743722735) (leaf 130877956847))) (.fork (.fork (leaf 16238491) (leaf 16254877)) (.fork (leaf 16271263) (.fork (leaf 50601672770) (leaf 135576150771)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 7 (by decide) (by decide)),(missingC h 28 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 6 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 7 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 8 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 6 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 8 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨(missingC h 30 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 7 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 9 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 8 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 9 (by decide) (by decide)),⟨(missingC h 32 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135710384883) (leaf 135844618995)) (.fork (leaf 50735906884) (leaf 16844773))) (.fork (.fork (leaf 16861159) (leaf 138395067125)) (.fork (leaf 17139721) (.fork (leaf 17156107) (leaf 17188879))))) (.fork (.fork (.fork (leaf 17434669) (leaf 17451055)) (.fork (leaf 17483827) (leaf 17729617))) (.fork (.fork (leaf 17746003) (leaf 17778775)) (.fork (leaf 18024565) (.fork (leaf 18040951) (leaf 18073723)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 9 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 10 (by decide))⟩,⟨(missingC h 33 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 8 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 9 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 11 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 8 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 11 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 8 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 11 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 8 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 11 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18319513) (leaf 18335899)) (.fork (leaf 18368671) (leaf 18614461))) (.fork (.fork (leaf 18630847) (leaf 18663619)) (.fork (leaf 18909409) (leaf 18925795)))) (.fork (.fork (.fork (leaf 18958567) (leaf 19204357)) (.fork (leaf 19220743) (leaf 19253515))) (.fork (.fork (leaf 19499305) (leaf 19515691)) (.fork (leaf 19548463) (.fork (leaf 52078248024) (leaf 19794253)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 8 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 11 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 9 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 8 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 11 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 11 (by decide) (by decide)),⟨(missingC h 43 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 8 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 162422973193) (leaf 19843411)) (.fork (leaf 52212482138) (leaf 164704953099))) (.fork (.fork (leaf 164973421323) (leaf 165107655435)) (.fork (leaf 20400535) (.fork (leaf 20433307) (leaf 20449693))))) (.fork (.fork (.fork (leaf 52480950366) (leaf 169671615247)) (.fork (leaf 20744641) (leaf 169940083471))) (.fork (.fork (leaf 52615184480) (leaf 172222063377)) (.fork (leaf 172490531601) (.fork (leaf 21318151) (leaf 21350923)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 10 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 11 (by decide) (by decide))⟩,⟨(missingC h 44 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 9 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 11 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 12 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 12 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 46 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 10 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 12 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 12 (by decide))⟩⟩,⟨⟨(missingC h 47 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 11 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 13 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 13 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21613099) (leaf 21645871)) (.fork (leaf 53017886822) (leaf 179604939543))) (.fork (.fork (leaf 179873407767) (leaf 53152120936)) (.fork (leaf 182155387673) (leaf 22252153)))) (.fork (.fork (.fork (leaf 182423855897) (leaf 53286355050)) (.fork (leaf 184705835803) (leaf 184840069915))) (.fork (.fork (leaf 184974304027) (leaf 53420589164)) (.fork (leaf 187256283933) (.fork (leaf 22874821) (leaf 187390518045)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 13 (by decide) (by decide))⟩,⟨(missingC h 50 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 12 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide)),(missingC h 51 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 51 13 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide)),(missingC h 52 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 14 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide)),(missingC h 53 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 15 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53554823278) (leaf 189806732063)) (.fork (leaf 189940966175) (leaf 23464717))) (.fork (.fork (leaf 23481103) (leaf 53823291506)) (.fork (leaf 194773394211) (.fork (leaf 194907628323) (leaf 53957525620))))) (.fork (.fork (.fork (leaf 24087385) (leaf 197323842341)) (.fork (leaf 24382333) (leaf 24677281))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(missingC h 54 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide)),(missingC h 56 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide)),(missingC h 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (.fork (leaf 4399639) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))) (.fork (.fork (leaf 4276485) (leaf 8246941245443)) (.fork (leaf 21441080778755) (.fork (leaf 21441483431939) (leaf 21442020302851)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (leaf 40134925950983))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (leaf 40134925950981)))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 18143619719177) (leaf 57729259741193)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))) (.fork (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4260111) (leaf 4292879))) (.fork (.fork (leaf 4342031) (leaf 4374799)) (.fork (leaf 79716807745551) (.fork (leaf 44532435656713) (leaf 79716807745545)))))) (.fork (.fork (.fork (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 48933971894293)) (.fork (leaf 64327134912533) (leaf 4342037))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 48929945346057))) (.fork (.fork (leaf 48930482233353) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))))) (.fork (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (leaf 4227353))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 18143888236565) (leaf 51129505521691))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4227357)) (.fork (leaf 18144022454287) (.fork (leaf 17044242358287) (leaf 52228882915351))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (.fork (leaf 713101823203226734181224775704) (leaf 4260129)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 4260135) (leaf 4358439))))) (.fork (.fork (.fork (leaf 4374823) (leaf 57728185999399)) (.fork (leaf 57727112241161) (leaf 57728185999369))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4227369) (leaf 4276521))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 58827026571307) (leaf 95111044505643)))) (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))))) (.fork (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 96210556149799)) (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 61026049777679))))) (.fork (.fork (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4358447))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 757673105447744465411428859922) (leaf 4358451)) (.fork (leaf 4374835) (.fork (leaf 99509627953173) (leaf 99513654517813)))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 30239992635415))) (.fork (.fork (leaf 65424633159703) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276902) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (leaf 35737953558569))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 31339638497305))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 772530199529286403885239795736) (leaf 4325689))) (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 33538661785629)))))) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244527) (leaf 69823350956091))) (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216672815))))) (.fork (.fork (.fork (leaf 70927023349823) (leaf 35738356228129)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 802244386511778662864833232900)) (.fork (leaf 48933972287557) (leaf 4227397))) (.fork (.fork (leaf 4243781) (leaf 4391237)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 807196751205662006868798095366)))))) (.fork (.fork (.fork (.fork (leaf 44535523123271) (leaf 4260167)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 62129454063689) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953849358) (leaf 62129856716879))) (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843434513) (.fork (leaf 62127843385361) (leaf 831958574084535202057401466896)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919368264) (leaf 4227409)) (.fork (leaf 4260177) (leaf 4292945))) (.fork (.fork (leaf 4391249) (leaf 63227757764691)) (.fork (leaf 836910939368709853920291733522) (leaf 4243795)))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 66528305946709) (leaf 52232641470487)) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241)))))) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (.fork (leaf 68725718556701) (leaf 69825364418639)) (.fork (leaf 69825364418591) (.fork (leaf 4366867) (leaf 124801482793059))))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 876496006111077417330701516834) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328477483107) (.fork (leaf 64328209031237) (leaf 57731273482279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 62129454243881)) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66528037642313)))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (leaf 62129722712109))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 62129856929839) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 69826438094895)) (.fork (leaf 70927023743087) (.fork (leaf 70926084202601) (leaf 911196409186092209084383756336))))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 65428794531939)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64329148555347) (leaf 64329148555315)) (.fork (leaf 67627952005219) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159701) (leaf 64329148440629)) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528305913909) (leaf 68727329300533))) (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 921101138278652443468940214324) (.fork (leaf 4227445) (leaf 69827109511283)))))) (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 69826975260727))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 70927023808631) (.fork (leaf 66528306077785) (leaf 66528306077753))))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 4227449)) (.fork (leaf 4301323) (.fork (leaf 4358521) (leaf 69827377979507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)) (.fork (leaf 4268551) (leaf 70927023824991))) (.fork (.fork (leaf 69827243728959) (leaf 69826975227967)) (.fork (leaf 69826975096895) (.fork (leaf 945862961526514563876414799934) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808577) (leaf 70927023743041)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590849) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 74225961426947)) (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 108311090339971)) (.fork (leaf 960700713901814876047806603268) (leaf 4424069))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 109410601984131) (leaf 109411004637315)))) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4473223)) (.fork (leaf 110510650499207) (leaf 110510650499205))) (.fork (.fork (leaf 970605443289509498214958530568) (leaf 4424073)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998))) (.fork (.fork (leaf 131405532487823) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 88520417992841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79724190703633) (leaf 88520417992721)) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4538769)) (.fork (leaf 4571537) (leaf 117110136283269))) (.fork (.fork (leaf 1000319631452539333066965942292) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4473237)))))) (.fork (.fork (.fork (.fork (leaf 4522389) (leaf 87421711769627)) (.fork (leaf 102814874558491) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547))))) (.fork (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 122606352326811) (.fork (leaf 105014032031887) (leaf 106113677910161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 1030033819615609697566438064160)) (.fork (leaf 1030033819615609698665949691936) (leaf 1030033818471898054197563752480))) (.fork (.fork (leaf 4424097) (leaf 4571553)) (.fork (leaf 124805644050563) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 1039938548413022026771641434148) (leaf 4424101)) (.fork (leaf 4473253) (.fork (leaf 4555173) (leaf 100617059360903)))))) (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 105015642808487)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4571563) (leaf 97318390292525))))) (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (leaf 105015105904783)))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 131403384971407)) (.fork (leaf 131404458745999) (leaf 131404458745903))) (.fork (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4456879) (leaf 4489647))) (.fork (.fork (leaf 4506031) (leaf 4555183)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 102816619585587)) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 101717107974323) (leaf 4473267))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)))) (.fork (.fork (.fork (leaf 4473269) (leaf 101717107957911)) (.fork (leaf 135802505322675) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 106115691389111) (leaf 136905775063223)) (.fork (leaf 4473271) (.fork (leaf 106115288719541) (leaf 136901614297269)))))) (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 136902151184565)) (.fork (leaf 1089462195056333739222426124344) (leaf 4555193))) (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 106115557187757) (.fork (leaf 103916399665325) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 106115691323553) (leaf 141300197744801))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141300197728417) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (leaf 4489665) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 117111747289221) (leaf 114912724066501))) (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 114912858284231)) (.fork (leaf 119311441666247) (leaf 119310502125765))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 119310502109321) (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4440523))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 113813078204559)) (.fork (leaf 131405532717199) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4538831) (leaf 114912858317001))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 132505178595473) (leaf 132505178579145))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 120410953392339))) (.fork (.fork (leaf 133605092925651) (leaf 121510330671189)) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 136905775325399) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 136903762043081))) (.fork (.fork (leaf 136903762026697) (leaf 1168683104938148213610415063128)) (.fork (leaf 4473305) (.fork (leaf 122610379350171) (leaf 121510733373595)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 138003407790235))) (.fork (.fork (leaf 121510733455565) (leaf 139103053766861)) (.fork (leaf 139103053717709) (.fork (leaf 139103053652125) (leaf 1178595087991454503742496538716))))) (.fork (.fork (.fork (leaf 4424157) (leaf 1183547452611514839356069363806)) (.fork (leaf 4456927) (leaf 4563499))) (.fork (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4506083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (.fork (leaf 128108474425541) (leaf 125909316706469)) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273)))))) (.fork (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 141303956250857)) (.fork (leaf 4424169) (leaf 4473321))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 131407411962027) (.fork (leaf 138004481728715) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 131407411798191)) (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742))) (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 4456943)) (.fork (leaf 4489711) (leaf 1228113899115946189564484649072)))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4489713) (.fork (leaf 4530727) (leaf 4588017)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576181) (.fork (leaf 134706483601589) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 141304224751861) (.fork (leaf 136905775538391) (leaf 136905775538359)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 4424185) (leaf 4497955)) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 141304224768221)))))) (.fork (.fork (.fork (.fork (leaf 141304224522429) (leaf 1257824460501553204927940493436)) (.fork (leaf 4465183) (leaf 4522493))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))))) (.fork (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4489729)) (.fork (leaf 1089541) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1400875) (leaf 1515577)) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1925227) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 98416021889041) (leaf 99515533533201)) (.fork (leaf 137998441078801) (.fork (leaf 98418035154991) (leaf 99517546799151)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100617058443311) (leaf 138000856997941)) (.fork (leaf 138000991215671) (leaf 138003138699351))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11677319179) (leaf 15033171979)))) (.fork (.fork (.fork (leaf 15033524320) (leaf 123154966773776)) (.fork (leaf 15033589856) (leaf 123155503644696))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 123156980039726) (.fork (leaf 123157382692916) (leaf 105565330604086)))))) (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 123158187999296)) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (.fork (leaf 123158724870216) (leaf 123158993305676)) (.fork (leaf 123159127523406) (.fork (leaf 123159530176596) (leaf 123159664394326))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 2236427))) (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2482187) (.fork (leaf 2629643) (leaf 3022859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3088395) (leaf 3285131)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 19932512272) (leaf 2301987)))) (.fork (.fork (.fork (leaf 2433059) (leaf 2482211)) (.fork (leaf 2629667) (leaf 3022883))) (.fork (.fork (leaf 3088419) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 25301532726) (leaf 28925411382)))))) (.fork (.fork (.fork (.fork (leaf 2236483) (leaf 2302019)) (.fork (leaf 2433091) (leaf 2482243))) (.fork (.fork (leaf 2629699) (leaf 3022915)) (.fork (leaf 3088451) (.fork (leaf 3530947) (leaf 3580099))))) (.fork (.fork (.fork (leaf 3776707) (leaf 28925558856)) (.fork (leaf 18322407502) (leaf 19933020238))) (.fork (.fork (leaf 18322554976) (leaf 18859425888)) (.fork (leaf 19127861344) (.fork (leaf 19933167712) (leaf 20335820896)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20738474080) (leaf 20872691808)) (.fork (leaf 21543780448) (leaf 22080651360))) (.fork (.fork (leaf 22483304544) (leaf 22885957728)) (.fork (leaf 24765005920) (leaf 25301876832)))) (.fork (.fork (.fork (leaf 25570312288) (leaf 25704530016)) (.fork (leaf 26912489568) (leaf 27717795936))) (.fork (.fork (leaf 28791537760) (leaf 28925755488)) (.fork (leaf 29328408672) (.fork (leaf 30133715040) (leaf 30670585952)))))) (.fork (.fork (.fork (.fork (leaf 30939021408) (leaf 31073239136)) (.fork (leaf 31610110048) (leaf 32549634144))) (.fork (.fork (leaf 33354940512) (leaf 33891811424)) (.fork (leaf 34160246880) (.fork (leaf 46574649350) (leaf 7586487))))) (.fork (.fork (.fork (leaf 46708883464) (leaf 7881401)) (.fork (leaf 64700539577) (leaf 46843117578))) (.fork (.fork (leaf 8176315) (leaf 67116753595)) (.fork (leaf 67250987707) (.fork (leaf 8471527) (leaf 8487913))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8504299) (leaf 8766475)) (.fork (leaf 8782861) (leaf 8799247))) (.fork (.fork (leaf 9061423) (leaf 9077809)) (.fork (leaf 9094195) (leaf 47380054034)))) (.fork (.fork (.fork (leaf 76781609667) (leaf 76915843779)) (.fork (leaf 77050077891) (leaf 9667705))) (.fork (.fork (leaf 9684091) (leaf 9700477)) (.fork (leaf 9962653) (.fork (leaf 9979039) (leaf 9995425)))))) (.fork (.fork (.fork (.fork (leaf 10257601) (leaf 10273987)) (.fork (leaf 10290373) (leaf 10552549))) (.fork (.fork (leaf 10568935) (leaf 10585321)) (.fork (leaf 10847497) (.fork (leaf 10863883) (leaf 10880269))))) (.fork (.fork (.fork (leaf 11142445) (leaf 11158831)) (.fork (leaf 11175217) (leaf 11437393))) (.fork (.fork (leaf 11453779) (leaf 11470165)) (.fork (leaf 48453926946) (.fork (leaf 96245555923) (leaf 96379790035))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96514024147) (leaf 48588161060)) (.fork (leaf 98796004053) (leaf 98930238165))) (.fork (.fork (leaf 99064472277) (leaf 12355009)) (.fork (leaf 12371395) (leaf 12387781)))) (.fork (.fork (.fork (leaf 12649957) (leaf 12666343)) (.fork (leaf 12682729) (leaf 48990863402))) (.fork (.fork (leaf 106178880219) (leaf 106313114331)) (.fork (leaf 106447348443) (.fork (leaf 13256239) (leaf 13272625)))))) (.fork (.fork (.fork (.fork (leaf 13289011) (leaf 13551187)) (.fork (leaf 13567573) (leaf 13583959))) (.fork (.fork (leaf 13846135) (leaf 13862521)) (.fork (leaf 13878907) (.fork (leaf 14141083) (leaf 14157469))))) (.fork (.fork (.fork (leaf 14173855) (leaf 14436031)) (.fork (leaf 14452417) (leaf 14468803))) (.fork (.fork (leaf 14730979) (leaf 14747365)) (.fork (leaf 14763751) (.fork (leaf 15025927) (leaf 15042313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15058699) (leaf 50064736314)) (.fork (leaf 125642826475) (leaf 125777060587))) (.fork (.fork (leaf 125911294699) (leaf 15632209)) (.fork (leaf 15648595) (leaf 15664981)))) (.fork (.fork (.fork (leaf 50333204542) (leaf 130609488623)) (.fork (leaf 130743722735) (leaf 130877956847))) (.fork (.fork (leaf 16238491) (leaf 16254877)) (.fork (leaf 16271263) (.fork (leaf 50601672770) (leaf 135576150771)))))) (.fork (.fork (.fork (.fork (leaf 135710384883) (leaf 135844618995)) (.fork (leaf 50735906884) (leaf 16844773))) (.fork (.fork (leaf 16861159) (leaf 138395067125)) (.fork (leaf 17139721) (.fork (leaf 17156107) (leaf 17188879))))) (.fork (.fork (.fork (leaf 17434669) (leaf 17451055)) (.fork (leaf 17483827) (leaf 17729617))) (.fork (.fork (leaf 17746003) (leaf 17778775)) (.fork (leaf 18024565) (.fork (leaf 18040951) (leaf 18073723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18319513) (leaf 18335899)) (.fork (leaf 18368671) (leaf 18614461))) (.fork (.fork (leaf 18630847) (leaf 18663619)) (.fork (leaf 18909409) (leaf 18925795)))) (.fork (.fork (.fork (leaf 18958567) (leaf 19204357)) (.fork (leaf 19220743) (leaf 19253515))) (.fork (.fork (leaf 19499305) (leaf 19515691)) (.fork (leaf 19548463) (.fork (leaf 52078248024) (leaf 19794253)))))) (.fork (.fork (.fork (.fork (leaf 162422973193) (leaf 19843411)) (.fork (leaf 52212482138) (leaf 164704953099))) (.fork (.fork (leaf 164973421323) (leaf 165107655435)) (.fork (leaf 20400535) (.fork (leaf 20433307) (leaf 20449693))))) (.fork (.fork (.fork (leaf 52480950366) (leaf 169671615247)) (.fork (leaf 20744641) (leaf 169940083471))) (.fork (.fork (leaf 52615184480) (leaf 172222063377)) (.fork (leaf 172490531601) (.fork (leaf 21318151) (leaf 21350923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21613099) (leaf 21645871)) (.fork (leaf 53017886822) (leaf 179604939543))) (.fork (.fork (leaf 179873407767) (leaf 53152120936)) (.fork (leaf 182155387673) (leaf 22252153)))) (.fork (.fork (.fork (leaf 182423855897) (leaf 53286355050)) (.fork (leaf 184705835803) (leaf 184840069915))) (.fork (.fork (leaf 184974304027) (leaf 53420589164)) (.fork (leaf 187256283933) (.fork (leaf 22874821) (leaf 187390518045)))))) (.fork (.fork (.fork (.fork (leaf 53554823278) (leaf 189806732063)) (.fork (leaf 189940966175) (leaf 23464717))) (.fork (.fork (leaf 23481103) (leaf 53823291506)) (.fork (leaf 194773394211) (.fork (leaf 194907628323) (leaf 53957525620))))) (.fork (.fork (.fork (leaf 24087385) (leaf 197323842341)) (.fork (leaf 24382333) (leaf 24677281))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348552,29856974738307892275596510602104842,244597423605448176702958263867608043532,249914984625695158228834904699001540628,200727545178449032575217684647669960727,3644649027684030516660369002520,186104251986539797038821883895200616474,204715715923834479875035254791665913887,42512821916204311943080085215842340,180786690887057399296261342489443831846,180786690887057399296261375476134842408,32886730854116157514563312765433374896712696565805,1644360053834124851059899494347431228936242,13470597561010530488816491844017154292746227763,180781498580256658232740009300354928694,43567269502090665129625028923592760,186104251986542214742670987781759832124,196739373710084838569004015051107209277,22717804196366732980586532435136575,3169205089899514502266808700992,334986226631124635566015735788138664001,204715715240452891677689824394535899202,3644650234838908657026756776005,337644439194149424428049649083057311816,3644650234838908665822849798217,337644682622678749505226878858565652558,18174821778778030903185250628276309,3347527697054309484932488564822,3644632100508856551023087980633,329668097554835392535778668967513034845,39674790119581311752153971198857314,196739374274607258476056057037340282980,25962752021863400093065534578921575,25962752094399687139706233443356776,24015492156778941549673108508282986,36348613611995264012430942070116461,1644360053834124851057981014944967000494191,196739374185455023761037313553412001905,265862232723678548598829126245079847029,24015571433298488652639064568369271,196735561181581219780415100482062913656,25962722379003041012121119165550715,43162096766047774152942870219264126,24989711368122979023220606944546944,24990355211791360284353322327609473,751328401830199965595201289394025873053751355124289666,43242750948432238402841872903016580,29858083935000943687662457752916102,285803329997958015855437189731939979400,3723878398533908730527130325138,206045106109543777319842030178771079315,285803329829594543882776625237187825812,297767842154862020708585894520412967064,1644360053834124907879560590187592115753115,265862395022569459364472591800288678044,32454242362093741088905258800255135,2911758290802637286683556647072,2341300877963929563555027474510490168103073,2003742094175831478059071972453712238383269,724429103592760930813319088307002816201993649027813543,4912455596463784758257670164649,148459851946,4437082994599965164110731022509,670546459621762834774945103569035456607885044357271727,2341300881777161219535163002771723456516272,149533593777,34887794776707811614253449079099571,244597423595537402833829644264231375028,25962752089563983807211123655053494,7405832655303098032860190200639126858159774909499028279480,41657524977320113908159717963498964063937754140860,3961659608259324773984574607551,35374632025900666463176820036079809,487103097633259052834498305780437666576614059545738941324945625290,212692057483966287548203083734434746575,32778592564370338614835167443816656,32778592564366796839973015209906385,370208171786582749821717556676824928468,329669314529127012267078770800868200661,44542568424457712653901311507501271,196739374274643526250824648695112405210,200727545010123037155373195676716568795,206045106198739534249954757431967027421,1644360053834124851059899494347431228149983,212692057454248473050364196373801210081,334986226591504507170974256626002563298,3410846323653959661689171363596460951628110154217490283866165580140771,30830976061325863755319075577106662,30830976061325863755319076650914025,40242687689799242288995239051301100,364891259803443086330102328435703550192,305741993383089884747231710163694391538,11280364530980378038400388012060403033425221266563219853557,3941850149484205748954369036534,24503042583960572545713160042516727,1383005856507937219655295756560047774142849795557298429,2674044785497858175912212893950,904031575804392245143645056591249485087655456158093568,24502874109260193320881697697501442,5556157812406466560071081201924,244597423595537402833757533893366812933,1101580559825538042718301262144090851154053824177017097,110356576607101797108096338200095887757124739272972,24015571422417713554258430401974543,1481004570367263352856031381048371540398353,277162212319352143432790245478176395538,380176407275923842260080016913644009504578146004177173,362232804049586759298633897336118448407,134470283181828374355261384539073572209962262991128,32453915510862602248077773164024090,25962752096817538833002882751959325,297460470062,297997406511,326455038258,346857443635,355448426804,355985363253,375316255031,375853191480,415049552187,415586488636,453708976448,464447705409,473038688578,473575625027,492368400708,492905337157,493442273606,571298058576,571834995025,572908867922,590627770707,591164707156,592238580053,609957482838,610494419287,611568292184,629824131417,630898004314,638952051035,650227716444,43486615319706200879726026239840628,364226646043264133107989607926538965368,366885102034833964853797222047099654521,43812262964150707576747827131453819,45110337178784414483880451213758844,44461359499843887198057040104984958,45110475893359959425771834543509889,45434994447018386152554990564086146,6383830012924291,6225499801588100,52284005576271794565,50986810552840819080,3419248493249596529510322569,3421666640036730967212560778,2115496879329675,142263740549316615541132,49581595109050618255,49617549139278893456,3332195208840690381024924049,138791063954,41944676733798531495709248820711827,41944914447302065171209562179834260,139865526678,139865985431,42269195287456958222492404841288088,42269433000960491897992718200410521,145238626714,359574347820303422838487100194582172059,359574348058016927552826283215557759388,146312368542,2273827090665887,18665034552262857120,18701067747328332193,43600084723349328291,44212569875162141092,44933233776471642533,44969266971537117606,45545798093658591655,48284320920782442921,3281414126274833993675510186,140938351020,140939399597,42593713841115384949275560861864366,142011306415,142013141424,42918232394773811676058716882440625,143085310386,143085048243,143084982708,143085179317,43242988661935772078342186262139318,144159904183,144158724536,144159510969,144159576506,147385389499,147386569148,147384340926,147385323967,147385455040,147387093441,44542429709882167712009928177750466,148458934723,148457886149,367549715795012918075909942556264239558,44867086978116139380684467528077767,44867007691916920606535985130705352,149531693513,149533725130,150607008203,150605435340,150605959629,372866627778152581567525170797385617870,372866628015866086281864353818361205199,168843247157654109884880,174452390421551515242961,174747574355527887032786,26520350248353796563,37041964050689364438,37077997245754839511,2493098273020409781902447064,46951013536911856089,47527544657959457242,3150828886963148346994135515,42269848960903835281478738002481628,42594367514562262008261894023057885,41864438482336106327835994766053854,148886192702352436609161210752733155807,43811946032154885476094455557788128,44542132587345121000604190248210913,148891385910417061623326733896392774114,43812342201985809133755960339599843,44461379309302662587322272380752356,44217990394058842542234905365320165,44867027501375695995801217406472678,156867078403699560462169804471293448679,45435014256477161523720047385776616,162184964378319173657598770715233882601,25835561211898434026,1782163117026353967805829611,1784581263813488405508067820,29150615160069886445,29835245866313912814,29871279061379387887,34375507613696463344,34411540808761938417,34447574003827413490,35708735832192913907,35744769027258388980,35780802222323864053,25963197756440607443559670334099958,40242836246231619887554211526119927,2363081610905133198663474913614994398056952,26286993318058866233089087030530553,37159692081219635016118158491750906,5031294213900534324130001359355,30830976061325863755319075576123900,2931508511770125558515583160829,2931578632419250345192301826558,2931520601028285667213412930047]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 42604416332267586428296105523244251569562279762389131325352957622097180322407108257236117946480512562080644287422208977679423649063390137089084192895679894358646192281939485075932981875618611221409255821881307114067674669037931104585360118606523716803987855025102488207778066424340320129578909217738965065915847916102036158217655267813330507179652016526684780848481988446544380109816897247486307569347819028512852822029249159797362834505000611687171057485679333369128404704951087270452856290853842549249741951553761667974249829329965537983884922115141931297036128797903972199940646610229669797196325956499324568710702151176698208239474605868116281353304284861466043053225354001630987451952976183247594300575624745723685333548548024798061947186094253753879037088183540273203417081412924885408135484393068192150659801461307049624785507712312477598391118114447562399606660020028340958735701971831764368346064110030801272245828121045533116013588008447716703740045190137271717864824279457624463081500716692589971465696644613511808520467555468004900984833664136787329339170415635579489190979108672618450194423240921326470375613820794510001426258589517800496317693174953717314782707379591308686373719141359997421432579571510619103709843569240758308457621823100460435580166918624364057045679074365656209113037384308173705567979689257790184131701739118611830169239463455134574161091562651956782843903509928459279099047012898764220785612934275636220110546196439174508350489799247811779534312428564823646581861042064889458284430156467866203597251778507141714659815718775842288546405047748469008223831958470688288483810655887920558864376531499024426939036519251305633069794316569323729696948723087983754245353801261369960148491216566240300963093000713389028283485670884699009583142946560944365138161767768889996532640635635444573425796780711309096444283217706018694907901413871628655790811136387712673163429446664616043374017798364126614983888265371033872696851651400556847737381966456703008452827624586460391635176207390612484865748786317063595305670245655389586698540663152140538250683909765643102547483766378864133983728641849335633941448566429338419621274700846999687151201505725010412764785670894356676129797943644567594446393109740309154779228865330516971907790900140529833241576450558273537877236538979021527798368551026693774292535604680419606759451412572742524388962403778808467915524337269793968773674903464752629781504603711255208641580240949188469254930275058990492256223864321689485159273706925717326731583181258866218540844557251569713584833905386726326758970389419587039681680493699676434382709009125513578374173333984005289753342091807037443221541103048713762350102591823475138610931630954093506459570355477506419254912453349581157902054335886173997660490794083894300544664865615672934562359235592399145737277046733720774650295884199192005314050953583549712840844577025183443261321918125820984872832636380701792952236678034252107861644831923915206723865252693463757310165080917214248854693996699167246038993243736203445199915847356462648029411033007773469204877191764424075178471928643663747642067282712791831663604455007510774459013038320006705225139517376729770021034158153926501104169397743360275732810742865322346929908157067323331924838447611988829969499234722002991623929361256797101651954024696957384809774750329695825179288987215968564934019204064200433138427804559547921272066402684824300528046668601170460619566091323989864329155280456224757593678528137351952871240681653549194607486971334434616807898898203089113035219551734006218214233915038435969242932230817075071404724197182215803327906259174645946785161585589983629865711387789836150426746057183075907256117776546457942429883160089056345798567973607939107663569655140595690309543925154124826619869641106751054847035700312026912214309282745915124443333512814033498020422859026544226127014464596104262566327504728547094841750481175718601992656999845164939596624712773045947718275712663063354736212702217267371649836663533651144516757246535323343635594346348703425204393523640646543938426482397665182822766002930000674455639617346897111782240174051539329336119862576867008811194958737087271891336121097268459873812129228101781195801807045978587629094577326380789277786655393047420550433354676671509212071733706967988565551275809587338832500439781374)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37322020676646271670718814619046400,32291636424574613711617968346075649,3169281252668908119266956415490,3169281252668872081673844429315,2852329916837526664636671988228,4437010451524426632295009489414,4437086614293820249297304687111,3723878398533908730527935631880,3723878398533872701730916667913,5070913132336882697304813867531,3763492480381300689683561189901,3644650234838872628229737812494,2674044787859293618926168248847,3327698894432680633322242052624,3327718239459457803828834079250,4516285764802221305012859179539,4516285765982939033117443494420,4516285765982939033116906623509,4912455596463784758257938600470,29856974740725743914825768683082263,3307908780684068547398021354009,3307908780684086572792720855578,4674732419752592854441660256795,2733473164185317259833700913692,4991683760158784831759117455901,4991683760158820860556136419870,4357848780225334956889704501791,3723878398533908756920509665824,2931567749578026538715247284769,2931509719957967308410813944354,3248480404358026903088705835556,3684259481425906158219732587045,5031297842006212819711761977895,4991675297235325671585865273896,4991683760158820886944415486506,4991683760158820886948711502379,4516285765982812925730270482988,215350837716757361802056450171237143088,4575714142308998702819847901746,4912455596463820795851050586675,4912437462133768681051288769076,4892646137688395506226247963189,4120135278462438790265752261174,4892646137836059539611007259192,3882421773158037992859834126905,4734189810446059357424277459514,4833217761362263787724288037435,3090043418600422826864724939324,4120135278462438794663798772285,4437086614293820240499064181310,4437086614293820249297305211455,4437086614293820249295157203520,3169281252668908119269104423489,3644650234838908665829293298242,3644650234838908665829292249667,2931567749578026538715785073221,2931567748397308810611199840839,3248461060364195340917863092808,3248480403177309174984658391625,3248480404357900795702069695050,24014927634359034497631122274652748,3644649025913053013600563106381,36348613611995264012428742509990478,24015492156778941549673108507726415,40242687689799242252902669551702608,24015571433298488742719854550979153,24015571433298488598595869039923794,36348613544294680262278551577203283,25962722379003041012127721604518484,29856964829951874714095794441851477,40242836246231324739633639013782102,41216391921713714539212265485668951,24015403004544226530929624579445336,24015492193046716318264766279848537,40891873368057206489992155247579739,25962752096817538851015082238055004,40891873363220765035519318435795551,16414829489969283978913743081716961672618578528,168823957093254055133703095283208956804547094123105,59459674890208201036099136939375703364598566099826459122176610,30506011848043777960030392737829477,4549711394572603867728902718383357571207631463,35374939035030261663501614721929836,3114405128405215571334709015980356638424259097627136954990,354244615838900883189965544579389297264,30506011845625926320801142173078132,353584789282056866021444330250694627958,24015403025096113002293316307948154,36347989618887365047954577283879548,1481023850745019859579198114395175669469823,108163253709872121097190598311940256327146248868481,5796875657428084449431003784232917345688172809172927061581793805472392,203386082170886125924148074849304646281,36347989610424589072672802137445002,904041075565377933207963107295520395877349276818805390,7239232804119049745371730425634590856876680098575943128531986326590103,2983744684386489142960206819863361318032025,265862395022569459364706811967606887068,1481023850745307100354381416260042961982109,249905249019560549562810733912290759332,36997244631460116396829827500610213,30830530399283615249872336041448103,345595066740414468456295779262844568961350184391630246117627966708198163157673,305740289611161949215212099532488086187,372203474579307724337596985681841820333,3479275619725248328983523385117586881175982767,244591987919657472651178308204752179888,163707363415856724000925370810305104239307542401716,212690516020836410021178806148493480629,212690516020761455292052988652118086326,353584951541336113086410922290035364536,24442994367447147274280872673835230526830547643,25962752094399687247816819930993340,3961659608259324773984574411453,2989189200878030173784345196095361887769278,36348613544293942338457013966607040,13470597561009150779875443102776468853170016961,3054523415326850358769313120722261384368835,285799435537612702230394078295844393668,25962752094399687139712835882324678,25962752021863695313050305719440071,24015403015424558907461287151801032,34888101768912445249923409650324169,5493116599779465950399694401165392193849310270030475170506,4516285765982921018718397141714,40891873368057206489992157663498963,41216391921715633288841700593537749,37159860451945310204367207345001176,285803329859305104825625751834766807769,372204042546194121397460360335843201755,32453905642403350847595833979310812,372203474559489802933572223882201469662,24014927625896553688260121381278431,4991680133381362016668612301537,265862476172013705378482625205320028898,305742966938750860027394045231904461540,180786690887019922300633359198328099558,29856974740725743986881163159966441,36997412994933269703086823031706346,5031294214637899650934769095404,92449970498403261689264237275154865040507857277682,353595011675925481313622101479824364275,4991683760158820886940388954869,34887794776707664004217072038154998,265862395022569459364706778965074809592,305741587804222453913786439643521487609,341258444614200906683808091031364788934652587824747259,2931567749430452586125570872061,168821191800840131848027118312841203506587338117888,196739779833653141571135832632496231170,268522230287298844784932952103011226371,285803329839493228493781202322612228868,16414829489969283978913743081716961676645405449,16414992826172372786782687032019830715854656269,36348613616830967308897256181633815,36348613616830967416983647238525721,24487437937580507170996104203012405320720847642,36348613544294680244259755021210395,41216391921714895419063365491626780,5934523216631852927391449112236980532571990112793424565022,30506011840789780518643240049316639,2901980534962489597410538748409165874565920,37322139518890043049210806425490210,4516285765835455165716335203108,212690516020836418285482280756957942565,36348613544294532688325962169226023,40242836246231619437187652528804649,108163253709872121097190618865302575331717933470507,2931530272730134617810258924334,337644682622688423272516633379289797423,180786690877146625427060645501893612336,180786690877146625427060665297129739057,4912455596463820727671933408052,265862475864986437616253205729169937206,36348613611995264102513930002240311,36348613611995263976402144514282296,3248480403915305045320213467962,200727545010089187232423986059018801980,110356576607101798487359663146360226311469650940735,341258444614200919313745958197302217302307576102359873,200727545178486508242608070025156170564,40242836246231324307301269463536453,40242806545342526317200218160272199,40242806545342526317202417183527753,40891804032532165086738498650346314,3114393154319847559569623827010099400595163079416817488716,1595459959802725429652189596414422045134519129371415374,3248480404358008888690196353872,88431287059663199562113333663126607758584455467857,5476929649892202222477537252178,5493116601971718406396048616201727003842744303270954537812,446096283949101959950209880,1030085803425866628615685378907,11683460271360928952060639893885790,1101589333251067489066889520813367703064002036593365855,11240795298959860601965833106436535297797788512,700481302871202686801690236637303278903458550925759329,19148843016445345784024781799428964,44999611164438374099007414796159526145790207688803851952984933,7131445678415403554862624919156131485453484871274688430202735602799466,354245183993966258135752028319805182828,1611651070329456825902422628406545120236398,26449272401930184010181749831209839,34888101785837554388561591849423728,289791500574969112473386972039515607921,289791500535351403996074101564446774131,79197344632,29856974740725743914823576639247226,1742442458415038590909604812374814252602236,249905249059174629048298761330619093888,337644682622696886934710375181049500545,25962128096455789640779783964758915,285803329829580036330057194135986017157,18174465227865838921866913830409095,158196306419287889152658631197619295113,29856826164950110480566163481203595,269415772397458143863466829732639541073837354066744205,40891873368057206489989958640243601,186104251986539796595883853344057594771,186104251956814728543199351196382139284,36348583901434321181318742463746966,7405832655303098032862185503273322958962461807224272720791,30506001942105612253966901412795288,204715715923878005484186006542571312025,25962752096817538851017280993006491,212686865177196978851373818865549480860,200727545634048443732645679314963469214,29856964834787577434037588602557343,3644650234838908665820970750881,244598398111847102154310699642569266082,25962752096817538850997489246409636,40242687689799242252957645939315622,206045106109543777319787973784808133544,186110093954344251592881015846999430059,24015403000916416018380011912565676,30506011845625926572996116450415534,3169205089899388377286107468720,24015571384941013092152927922164658,19797969284462789753124849940698035,10794834846150292915268020629002363708123714484,30506011845625926320801133582128054,29856974738307892383735677410907064,24014917728420868575359661779751865,25962752021863695313034909334672314,33752148163687155421931370535359419,186110093954374476067059418622939370429,904041075565377901303083763644125965554756691874288576,186110093954344251740454968437212713921,3723877189608053087101741962179,24016086405474498940258565040116677,270821817014423907130971078,372203474579310141894088338353777873864,24015403015424706445376282910921673,670544267369176169326812731242779877787254292489442251,312386754247302770771063868641799508942,4437078158896686718790319641553,110281616394893521065147590393806133292608586388191275030614995,181245382982185712364823453995543567656016969896919,24016086481643909323871688017056728,29856964829951874786206165037913049,1287202962679106736687261877917840783126101621098419162,24014927634359181999515119844037596,305742967166545125882749791263095395294,244591987919657472651088141645614846943,16415090826825700055800632573809323406120719328,416363076617914997764791426220271112021601466768514803654640800737,25962752021862366931282223063634915,212690516020836410021160769758677701604,186110093954344251740617117814470775784,24015571422416532836517127920325611,1377018814961397298710094143134070100016189727008232428,11280538132163766671033091220603819863560642821651993859054,265862475865004573717246933364547752943,30506011848043777401511467148940273,3644650234838872628229469377523,29856974723800044570455812294874100,196739779833647096794409754901029819382,30506011848043778176200975827375095,353584951580955029456525739244800513017,24014927625896258540359344638301179,92410168387665774227122023504932788791712350715015085452301308,29856974738307892383735677411693565,25962742186043669632272908510729214,30506011840789780536690616122512383]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 13313311423107115211246227089538336672748781519401037179725486836135699599554642490918787125037908244248233054972463114330712292935258600060643695294169765518005493602026138781203311359403452447688036492376979885949623573264254123196414255374051144215199811372300102740151021462101619321542628149030443469647926628707831620353582043885299645058179189285572723200959439091273666414813051550198355449311136705640956226652672074044499461453574423535637972345475672226914014874901890028369296062538502154580372045963250028066036163619344658664413805610501775826766222717878518526508721118691937723903109279593390814550445827005064155287321024824288786045640564498082552559060703828120601947498998126212583915413099522231513294993551994734501535532437846274546275190312576795917438383726322602404863421934200846794783057618130528034646677286775235067948121021396690827537482948523564760843879642222784389962496962660853949334194017234678600409689429272572572766105448758378200809209006765127043777986775898794897731449873144828576329226881594729253423200395178188581811777785172003002070281967390118705747038841057455538070821641495029675742708709393398670957492914185530437345145322335021127834714192724271722054040455184138660129697446834293789558283762576619112096122728015875876946497314161823691476392808719577866378197059485025057765990953222105475065315440311518129114315670213371699728623842250823562523928065941392925019182836656327197866198638068831985788339681332305905650259414881511435877672191915743983662756479095067089571113298328296099999234487197819070378596395065600979808687984427865042155434950603041149275399642468511239409510948026099538690472093548370118493497744652052170735921315185373000145714383173716339454317511766972072602369283070305022835232236877206653693909285893806182741457111441937409493889443889322137183052162527126009506393603204580703625590783050770342522919673204211417716689105957536115666829608317380324963716522137896689373769726927220825120553276442678291812314484084085281834950277995782190976276635541177614310786478631207837785675658885382828781611179612789371241962273995597463255176112382195237492432659387786793008749627254053146196825081081963074365368083041544531999519697133296271029313880799355114686637155625911881527523791981071352557682907191936637868114968666596565354722109496868456013883204130276959153228020595525369266133973190055531534080479720039503950678795983210122212369219763651800446899131088884543689557948848459654074419181159346782221414161365303188958321668055509891251851992782077169802933663415042327812868927865541313631672431476151082368182357231238314553450469706870553188397531451469503998145089045026774523585963452773398608684791906671056474750588429079235547207844873844348523598980218880040605015608753588323094528724095034809252038172792526019377408429661845527992588557797696141435871723317753707355128948359155285160402683693506623981053269568266910951889702590165792510766946193906537568194579806674625017094059218061502901803678255873670672132044838438611718974019650916476320016763630213667494636282807294867032369267571217514876203168850168659789782467085273658121943910164233288958095975853200895821653244541531798080642274996935766488772244054952335655303503639261954837025866973063673965046462614430378798830817920910524514263169904296781781752895245629340679767552501269492285037444024208913663651160625405822870746952566195134779630422279067185611237364122365194673432426745867445739277716610204847688079052271930476924011059759671131152835220791938307480066266703617472742639776644721207790588935685424973360691147357979151755100720520228762914804553626970363872358661288780648541777096673185598158096247008915482938181568603435453054644992367450977578437922426238498795934743651736996246677405548285313828200973371150452856028128094965261609450740347674003558333488874317064888333802785501582346681270214559735858492378528038262383213570540655586307153073132779411833688707313639900199604721508452603416669376745380179858504194182649497593409870809694237511998253266133916697816543001961571697610)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [25963197680277837977869680838185991,269408099157033899893044085076450046244453651451057162,186110093954344251740436954038166361101,186110093954344251740022600882215719950,5427436234807343818367428924431,24989711416483701102559725712348180,25962742176372263093350481607529493,3169280052597579692217973642264,36348613611995264102518327780742169,24015403004542750683297541253534747,12489636984209310599269440297417333893134586913,186110093954344251740454946446443582500,180789044280397931634582743388680098854,24014897915335315691232747059418155,25962742176372263093370273354126382,212690516010915964745421141548668556336,40891873368057206742160748763059250,22124680539817591831485038769703506774580433971,25962752096817538760938691644265525,1611636444846032052761212015524481206031420,2983744684386489142961387411484078729335871,29856974733472189069193388112516162,20852535692034681337991861233947729,3307908780684068547398826660947,353583896776796470836774495817057768534,289791500574969112473224703885473125464,50825570876210326875584890894081760239762781936426174959850585,19358364556534851163451186492586312666140152922,41468604950067456087134,24015403004542750683273349849846883,285803329829580036329624637465257284708,2693930422095688636439908979815,521080087233504968323372143,4268688076240276250984012059764,25962752021862366931282220647486588,24014917728420573355390289171453055,186110093954344251298039401627434095746,196739779833645886687998519554443842692,2931567749135250637747737105541,1508709613137687583538751488207286532078436129401607304,4991680133381361948492717266059,206045106109574001498440136028421133452,30506011840789485334709255087101069,30506011848043777960030392468411539,22068687851210498055109441380160661,3723877190198438969444136555670,30506001942105612037725949040301208,30506001937269170889537466087019673,40891873363218994166102640828257434,59463573888135735231853487001865782967955242557707362486195356,40891873363218994166107038874834077,40891873363218994166107041290753182,285803330275256584802972368088396666015,2931588303825807262225699214501,24015403025095965428340726094664871,481302395789063391247842778750925999636317164992543358926863378614856848610475,3114405128404368115794575498625901202288844238502920033452,36348613544294975410161736666748078,26286993318060046896767398479762607,180786690877146625427060645504041391281,196739780002075849433127916062397174963,180786691213873569667601768049503638708,5308422302316066243667432838326,40242836246230734389795478748697785,24015403025095670316473141196264635,24014927624687332720740317417149629,24015571418791378817263514471896254,30506011840789780482614431218177218,29856974723800044570442618959860932,3169277634155644630609611986117,212690516020814649356425727430185981126,3050580465614582504431130121418,4912451970867007538901256017109,265865153450081387399248813215248291032,4912447133983083493446827644122,34888101777375073651259213396514011,265862475835275876673440246468148991198,212690516010925636151978058582066205922,212690516010915964745421159140854600931,354244615838900884223001227105633670372,40891804032532165068693313815287019,16415090826825700055800632573953440793757127918,2003795266946496588838275863450103894021364,285803573386873259675482277098955412725,25962762000337853134059480454010103,25962128094038380849515685307487484,3248491284690277327364642051326,3005522755869429198575167643293204398216448,108526488133299009831561073355861678816728130360587,30506011848043777960023795399169295,13247584645232411431826389220323778929438594335,36348613616830967290882857672152354,3049095516132774056459739129932759820211491,200727545178482882498184913062997464356,36997581374121425610610668426499365,305741587843836534728106678668784702767,265862476172035466043487901105787508018,4536115777825355249546074101043,54455112777958980425012,27422946905149826026989546490664245,37159692092101738334143883918808374,1426203646406363384273394832695,21905774902143333542426947486848312,21905774882800077508576728058008889,23853123972658047252902510973785402,203386325559850936588295129537867519291,2931588309728765365812755436861,4437086614293694133112160032062,25963197755239945819331059543708991,3644649027684030448490648081729,24016086405474351366305971874010434,25963197755239945819309065552827716,4437082994599965161911707768133,5159836853209985630387390551366,186110093954344251740454968436675843399,186110093954344247017656118012570506569,25962752096817538851015081432749386,5199430377267353556949168985419,5546266388730122256313482351950,5110327712200468000577589482831,5348137943378281918468561474896,22068687852418981315028874801878355,4991680133381109777699910096213,85507971541894859228721952714514488351027488626006,1666138785144305195157209197622216601212247,25962752021863695313028312264906072,2931508511032147689380639905115,3723877189607998975727633208668,3723877190198438927662693782877,29856905399157844589160423312758111,24015403025097441167866622859056480,24015571384942783979584009139950945,18173989854052098290133653684360546,18175218006642707717691251696342371,30506011848043777959997407119578468,265862475855098635551324661907005347173,180786690887050145741343654714395563366,1524613889674235733331745222937264607466855,35374988619123491063346348387079528,2003795266946496588842850655980383863051625,1524613889673988106633538832201523877123434,1742442458415038590910637794005344580048235,41657524977319446616675792362226858838780171883884,724429103592755484300714002958611064868642031043351917,670546460201625782030767653344937378398759303548769646,1611651070329456825902275018425158424860015,7258737046891569242159645253447683174291184111379355374964,14274088619335996136739946431877354068587582838,13471261792859105785240637401434445707944924535,1652315302386369409831372022007129937981988254809855352,134471354156624449348985499728125682831998405088633,41657524977319448158416254658033963592196535981434,110356576607101798487359603907814437536325272081787,112692023440327360530429174298585786810371617257181347895055741,904032306555553959089378686600246694100966922827076991,1676260544721728074391595157167801099542558120644515201,87587343791331502552115155691013480483796683720325065899283843,528333642151192743371609477,55635704398676391728518,44867007741484650152229848714679687,43812263020971992040116267060925832,45110337235605698947248891143230857,44542429766703452175378368107222410,45516044799233774060102301738177931,3169280052007283877461758481804,10794834846150292915268020629002363706244437389,14274088619337862673033919497624092194050938254,110355506171332270396682402819027104447519955096976,107872386159347065404812297706829627713147262336835170689193361,870531370080891587672577445133199646812255966464110723176371164562,707647313808942886758588106803519180170626963419207819733783549331,1524613889673988109053161358861851901007256,206045106198705684326987515821158077849,37159692092102476203906832300873114,108524213413721982187621044777635611778373124199842,3169280043742926342063968490916,29856964820279139541230102888486309,981873342138933371906910622617085846730924689570502054,24989711405600417246976269611570601,388070205934956382462776748,30506011840789337598651277476894126,244588255886965757657746647278043043247,196743917920633251310779948067138868656,305891292909531757038409137,244591987919674398055284646012853327283,244591987919674398055284643804702348724,25962752021863399894898354881598901,24015571384942783979584009139688886,2765985240045113066546607675717258051982776,25962752089563983933311912147686841,25962682755250377395092883033855418,270830230279067553111610811,289786876145961771415217476801295685052,270830820466905869969659325,947461096654867912561254950968505957324229,270824916499872821079840198,212690516020814649356227553649929000393,270830820394707538443376074,2177945404801116451703865372547618703939019,270830230279190698413921740,291384182857970230688617933,270832001382820944923727310,305891292909544951177942479,305891292909408611736098256,291386101589495107333526993,305893211424870657430001106,291384182857833891246773715,291384182857957036549084628,270830230170981162054718933,270830230171095511264007638,2504627111924215629338986356504317352383959,305741587843851042723385769756939654616,284130627904244862528394713,270824916427797634855867866,305741587843851041837942054218881177051,305741587843851042723493856147996546524,286549217719415873223398877,270829049507276462326420958,276877072878457502283732447,329668097554835395339629663390030763488,17841815864429237262929107258300729040478672353,2177967338442250755864081874106772831606242,2700641055169211558627264275494864922482147,305741993492034652390198910589082146276,1376997623410690685826831989723889513630128999267571173,1383005856507937222979258181950836295823292587688990182,2177956038625102553789726595499323050825191,305742967047695627522805307467467462120,2504646386054722589133434391248329226196457,337644439194134916284836273433900094954,303082807333721508659821354806889813483,2177956038625102553787512103383999290840556,92449970498390631995033606021032062522062442730989,2177956038625102553789726595411356749927918,329669314529129428937621914597735142895,2700651024622628281862016797388379198461424,2700641055169211558626378831779326864004593,156867322149180224468718531580864632306,2504646386054782010256205533217062442636787,11280538132163766774490894059969612259869155905074123642356,92410168378685577282737819332521692779030023799049804654417397,2765985240045063548945036260506262087013878,305741587843851042575811817167263241719,2700651024622568860740131099135184040498680,329669314529112501467426206134460356089,11280538133259982205469865371114942027279458763262096971258,2504638410686817210325026047785502884894203,1640341584668573676087893030406873462401469911719613948,2504635087616827741990714690168318031435261,303082807333722715814591265836850615806,324351753429644615262514143721602323967]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 874617244139074827919221655994375846912369321802947018836010089273050441814931010220203138273484527484747128024109020871686468103993700978822555420367108735305031848716787046198902520235832208649766513378843515970709234482064630348872276103738148810283995232160101017193577763686973356207414580305523325912032387854062849840741133968884709933778884643338037587517326952952125964317471236841815474298630348854509285217307089291338198776323289749379423141372268184027210620148846631583261814962777560718564092217258109945976348243366330235522129007494311658578106793436204339663827914606155529982939116834911352039912757647606929644261693501248378241974067072143152864978918712965703423946473314799913495070863790171738780389621706026653153720780469512074972389826186212017904673186386961251405062666492236889596714609693644107471155559965257873871886378954314988284171505692000798786624541144574681742400893765302577737430909866607377176565781669701853986985396850121211324329044069306459010399818976295197182716239605406540711451548962817642608927304227842870851256707568825209313319482198351607995080708398147859740656596181975726376154647675421470072681195684933731059497135752980656593944741264633330102694813479065710143891028045758207938760132764548013135216600269732485503511995594130409960027169555576850385971428949655782509519327725344960016254132229534325131044898284946913801573684326888246838180388436526048691113463383565732674790709293382560880397989184466276190916128674540196349051881915032089787309276010571012460531850279460364375488735087649241426113977161056151541375784550989557582230792437931882614161064919944070258878363588235229288470036399972269697951162605070207636349447328550294730560814476932092389890494635283585813399596998862179558102313370700741637749595986825848828707566369014785691226309840441924363317319808911121624888944641082378751116226776438290282964393081696312147236356674295519590843861060855778668841369866112616162086771826576358404695599972650989908321090746164609874420994849364173991506736922861285940603167418376170869231863948990411646793506713043935835674740494238427323941249063787549661668948043482468446015307980540107114747699913485692064909332909681714300746543256613116267820192860596725610881202153505072373831181049591930934652408991617378197300103846353462826727676883523109472299524981326526072196992166337701695441587914754226213912879246708756740399857929591401179869156624652890438569568415902694660164635079769393463000771198582031035776041101169410676888797164866415408934963338260598233961339446365579390164590577659703370490272010553138139163302123870990660639707339094363190234086973286945005075100258649590267184248551310645609695879022563544412964076992214414246543339964522720443293982792413861635425292175073747414832353635546164824762598905654627144047211515232204864249680734875236279534556420355952548146910040194033560477718840602008996569188037586338701751028462553998242073444548401400482377869032103603133041423986553394680986906524263970045888319555622991626255356057131359135917509643160974107413832722714214168007917304781756888495280263473609006503120480623229816008842742169646575886623333437020826485015725702445217819461429673971815211349594751208256305632456822148537889789536565461858809186216411678478277757018376914423875974530639721954888165536692742215280941665395838511251859809783867991236036357680547342636637365324782249841849352265608341068926033741038011517426429345871316889477201729846654785874274952089595706396560446932535625476469297525861026205751673126367351318239794322981852053999642871549537472292536748290444902442220703277814523175647978102270671104028213322271170375995610822115856565032190608639274562164200531375597747693970936742045196076238203321601465723341746599810474935738984736669520329532793642736814769908822040692603784237025740236911963372772525250079895209956589166506801465467989755478356027480091108650260952928741850198256647237244474638352919759411676679482728509357501107029414539064484445537184070318376291680467697338032751715996979845975636513521736)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [39593719901079664444592429204674048,26286993318060046896767403043165697,30506001937268728167679700815877634,4437010450491282843585693619715,2700641054682354479420796176989162899379716,4516285765540217175348414256646,212690516010925636151815924593944466951,9809162813379557668365207738423880430771185112591521814024,24015403004543193477223899436586506,33752148201164298551842643976754700,116933333969616434252208668891460359412122296522262,7847263242607742227210763747446380634049648053007063193115,329668097554835392978500526735466337820,2341268975356205881830385299460412090521117,2700651024622568860735556252500135892096543,4516285765835365080527230211617,29856974723800044570458016686970402,25962752021863252519119547878774310,160784627706615053042306989768226414787526609475112,21905774902142890748511584419681833,180786690877116401986188154424785016362,40891873363218994112033057020745259,1644360053834124854685791491456983064057390,40891873363220765539926882532464176,2700651024622608484495303995781598515959345,329668746621643598335534879246536545845,40242766921588976751985115715245627,212690516010915964745403122748622673468,4991683760158784831759117424190,25962742118342052648240021454493248,116933333969617100732574493059120497116948065424961,6154882267792998118155888962715863578686179963680854447683,34753566459996380427636555832741417969961038425321494710163019,6204293315465299297009779227680581518516675995410050848333,366309541181893057318065744,40242766921589124758353643195340369,148891386108538248549245806503316067922,19148813305883960231054804305450579,19148813320391955510145892460402260,19148813320391070066430354401924693,19148813320391955618232283517294166,19554461504001622323286724602893911,146160913993664645504582518533606472668069180741208,168814055551488896427583513090851558830785872402009,20528017164976754929683602988209754,168165516615498042997280550515189880411,168165516674919165768422519248406320732,1370951390824776973459940143336668435235965802811627101,11230833793636439074999022904843134003351656539216624588382,19148813320391807936193302783989343,1370952487040207952431251288666435845538823990784956000,160190148710119234588937087688848578145,156867078720650900277579470503995119202,110282106820409015190857199205453849809760295960876594629088873,196739779833645886687998519554444138090,40323648944183200482048648422626925,11330096293705026225103510946061609143865775811,1481023850745009956058883831352976476477126,1640342679679731728621728526829996197254051935277815496,2765985240044865473703047195102971961939657,903431019538705223500159679386016293211405804294707321068527720138,13756446304436467203405077736248056643063127698991100204750,15420191354672873053240624871331909448012343380280003528324368042550909673874591739589635927840632,156867078601801402951265276338630956922,40891873368057206688117553503115132,30506001937269170889530869017253757,18175237847540638669209475918534526,1137485272824870849272222034401873831250934867679418241,1034939118256998089920052028298269938809910853744910658086736035379214079378844448798959310757,1285061091135908147625021780649221359540134,29856945022911246256150563133101991,886073374391272427328570684649744656301828423364941737,904041075565377933209342845938665680750456446327723947,8478221260739914243916026321543417309393267221232246965922505374030849457737729842758011056134066,148888302379965185813975259423152314345,315254232085284384550766894903622358130489986170838807708801781493335061589313189168842942520072434282386082945406971,11419348281140943307319477128003183586913032190,590625413119]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 74547410169606026003279964883688545842899985892358537442035729147583051164632122569861684071097703537297317625439116352130868163412635132167971644443481158806314372786247628958292130107850984883423238817735886356833835399183919466169762491069896093719446602548502246305019911649839790247975289195761582857039277738405737420677590869434923807040018035170513326378136458530406405604247237659592957985093504971715757280021388951700967071116555065865308545823903394475028459525517665592666370800880059512946779042529193116675747366411071962094617835754894513347480418752221860258557322903138529801028921875768255077377832277205339571191767923099755851552138941740993986009662927422375238151439400832329717519562344487582105234396446679685275862057902109450016158881888501710144136761871163918231468298299041235284281544356835391135690755605413957634543601912668400110257766232566351061775717299174111084244960912014844445180985375116901085357306343726828205908260687109063346899832840725342578762226294203497757406357797591438036950246043399612959101609823054575336184982381740768416710337787004428702029061131695549952780820653978374853847211687086161355719903980491379003147369066567597202448888645652022144238818264412220252989927039080745932939227134975775452197809157489759261595825384795841915195067432742045001599900982197590078680788724086676791610799409729810641581742375228294031947609614860734043322197172986207117419950586884927559361345675611991952921245176538045725579826494416008344689291972267979796907717793959080818051083103787471003888875031680534908157010662486730500189881501085597331603874088066110803832553598126092106300540200157759977680350931327234349148103758304454902068093758568504652818356112950271534096732180127044248159702835462668468676782745151837320553162703925568219731405288191813717091178511162720565398500358302139243106164640785210576991132163442792106254678255784981618838140400195063374644228835703722748314105326610715288483686689071373890736558239765937139989958164143749091649331602079154741307841318772950907044047809768256641606149149670671033668302965166657805664951504715251163222054427446668988418157135458430096055303213365383064744756621943892871573567779022974615719450034400512258215406647264884000169946332569915686103309381270132940828687435679024935201284575208707942508002739476668716299494993161178412631576567311439103364053332791467264224204076477023435026119904487158010953633163762973950421209486635824721193626059147031305411508160297287748025516797216553430020929395867852799906552800553688233452909421800061510492940298367957215179748151561203929564098365065131529100371635914161797876553063150189632986941067283291325198953835519132401197259676635780054315877708856699965391800129319400191391605851847112028129060018134386068014981551753544554916009829941612220946090516121192906480553415475428909000118352301266592287126698594111218678747512627346204144430360116713452108151641910544909531483079043185485032734271217255347223343172338345168394851267148880387101207578879257451716280503501812392700133651572240158008)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1524613889673988110262382308340880082475266,1524613889673988110262087124406903710685444,12489636984209310589363497704006218182606199058,30506011845625926320794537317669139,3723877190198438932060203424022,2765985240045113066547640567284596220500247,2700646372324583613533690798339709662009657,1034939117892725412500988930028306813047571393915140305329799798077133251208898319450449746236,44715231907040337172797,3733735970368301969457898133823,40972686051500053935614960463780161,30506001942105612037758934926006602,353589089083546430226425327349546457419,904041075565377921906117698301859367216473538402982220,186110093954344251593403483990167951694,8478221253777206638511745947898470653292719863918413175470413755744910888521615151867675770198457,1219656418840181257241238882061907650976187,3834810248295248946245661951136146963914339222011257927703954600140301359237616325521160447191000578095283971684667286048332385207562879724053536569250702877535315035265535]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 380678601951071752894016017114368616742310040162103985256212880611360250437964875988201515622864634948869490136393524593611588131942615825077128658102201288782262385677256549440423981977279376277339541480287730948553408564200871863318847116407126660159874017881377401138380909783501941853817804273447020120067244294755663527962313437455072779384198099500004192315905671112483350110253120001985854855371547111568605737918020610677592617988006148129171432844438784641994568633171676913785545476120226615234296724536552735566007237176761420300773222459335292100527353814763215208119084672688864617801186702057938346192721302496498915248603283003496646033682222538309180430544120550421097076039088415657030259703666082811883180015643803512051868131427253827771655167473925181225681672396102237438090760382279507529823248974285791177236090874399288593829534689698258761134860986453342328187607007889039742558101125142032315171472736387615236829289450418802988935967605636668795076486181852372459461783874393240548709500896316887154708281340286335789032566737157806435104952390356028646698612862639202920234721673927272262657527166339088346748977580655847307721049572535292794052190021924225982634198243284367498528265826804425311776489659129867480775685314115533411416824205923722574973484409489909435294120925226081201686346905892949600432235168413043649971418650031582537955469062679670401650952997528649115757668158988822506496569469973213662373628555490334994680764502565711447774286941928166955140592296920882547717631111062486312137902117416288108020844816582199981699269616186873893460725244323918040981026133548959518388306181686051941119499740469355070080072122454635578572522086500973039237529063521392945113493248853423656750151725480203476817184268895867795568766538682963361975314770656999759893125682036288093250223904802976649460644614287307732461817270345335707090543397533994545574999176041201341046498053828981983629900777354507421362163460270922337082862735050615133763076703191549512476685337251901451125646926185184589814729230136476101020553116555289053629269732405153304514894442971675852885092826163489481533538585556933905286672920990512557149814040550134259337372503178872470934799306422198569783262655705272608898665726108466565062896206457348681616528133975423900592364507027103756158994446294511172732282719016345418397715077468875140903686551204905432168043356318923827446756921639988838239326610373626370207995232854190661401234328894069091044173718048399003570489966570482402711303304848199563910424593393351565336021467896888551746912585353931973510535404864016072570221510895187718193740810823277225748946873694076982054811673067102547286797290379663277573606025556089622610911097704736054001306319551809769602412833300112930155786233215233062234174864981625390878865140700840265529253981996376)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [126335341539639332580687115373965904622421031031892652346023027978275815142564823946074806,1524613889673988109053161340821071554943671,30506001937268728167673103746112196,186110093954344251297733110668183476935,12489636984209310589348990594170842632509725386,2983763960870013061154771224901194987084649,8478229413857051945962760945365816218627711177537198619728607485962276807034927736485079947516826,253322915639768136469358581829384289643655810263176351565902531038696444107710,8478229413857051945962760945365816218627711177537198619685051342996396683711615786733813616450517,108163253709872121097180694791625973284947055877094,8478221253777206720029375666527897064993583481705760294058453605560369859299091624948690692709372,413047157045322898972793224910102515964015772699378157654212975615]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 59715763963129050155229045512550143027532110279048577151296733312852042151261995319417303057334153342638394200616131651428197451341166220653557277930800459268030370133431380271350010269851722259063506397276083123149392340248095312294232388768497396769867992780078377039498010997461435843956069679494397195373079567239537730827497630051752346228733685348569365194811234290132959077203639316990253724496733937619296445392963781933845199666508680998317208484741185086068595751025702438445712686801981849659801866296629320370170383918350981802005267586677672437196135237429190937792004313928631020548623518153636951876387669915915347635644020580648050938459586534647229965077007764842540799892257979218938854592687527047904352843169704307793774439315443740181203009344399394159364217337921817070881392918946167867224376204503309882737560951072544947857931794785834993079155123145381689519793273672351684057389695224518853245477780360142761336450003821883399518813967499123205962447428318843926651930993864842636216230011461807801005585773897598130353592411602947335629188718691455932317249970198221270331861063249112468062301376752058422776304660829478560928026611059717711156962986951800826678949030523186277473608393482085541078163172185518518934612787038217733497571140022524799443448606088340536725518022330729157911585357844862046641996308972587066597469742557770181342336311879942238108486173169778501094335988955807016077636363927803291572462730364436696834671477019590772862992993398179890450840029841697275562622856830995126261332500016531198269771128049160376726436443463722839032082056279574813207267753378884164756419497710130129544995101593353789331486321864641964278729743988969315802630364001364712313254615514367344484776477252240400830976908214145668804777419993200054654051223403438533033104564565298313832341828396174354065243779376000706669525292418752760492038115207497279994244749939909097665565941448919612811376693000402457233941336791071628702204339208080665409854996638993367713146225463261267697357720471011579914910830729721595529443990895415580955370431448745655528784656595522945383813044445895199148827176291906746751114973174863415194741837393694791268461053851310661580973778215406134534676035881978987805875834069934155651993199596195223881379804247034730688364755033137320056827068208438168957849986682023075859550725232548794540564316033662726029050445387622043175878766566229332763451641382198369420611613156636891115940535686621759916302539828505146669093641241246815676731364813432267498079583179932485044211504585431193874111271921313359459600042998618141316570433155531581045428652090465417816310158050837982774362284516445574662566934387455003570567732208470831877857887048403823677454412553677278430605986121221395457169768510169861939342669988434877383896722835853)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1295944143566178621388550335967165834239028,2700646372324504364818256684673529566075957,289791500822561956476607513468725763348,15421794621538004465415907638423572341604129764635333538332886739062184704657454112025,2765983245229316126888525442688715728493851,40242806535670381890522439967317276,30831451484703054108043082949106973,232140616978426982589832485,3060322583536550985888293792756571278363262255582267049564956542836012,555406625929409567760572181243700776639789,25962742176372263093368073793871150,244591987909753951450911032740913126703,372204042367918662496844026003077864754,29856945022911246148011396324302131,1742442458415276322546730273846432054680890,6154885262410789754812506545413178521960051613177848864067,14274088619338024991769347297057752874228424008,16415090826825213277970147000060749493430132043,1524613889673988110262087178450099239034190,90471636305,11230833791809695919920201006508899382129093299661292576083,112496207391879945482244676823769701351642450470757402611752276,92003064003245270397774893242473136895231566816656835505167701,3179084428597937832759425867117,2700649030780495934650002492287650126765422,1524613889673988110262087124406903710981488,23728684425434115670648450858329950713468231027,337644682622664241361797356815573720436,20446887501162898732544824880143734,2700649030780575183365436605953830222699898,2373971972629017333386412074494846662253999,156867078601794142607333275491098828209,1034939117892725419737994507360569027020757956958134665940562460723655397840056986074551000499,26726716547044971094636464504268702051424379239457175659294080521734593974,3169281252668854067275066940856,329669314529122175382704226822686907833,329668097495404599538653389506646252986,25962128094038233131441308874841531,4991675296792387605841491697084,25962752089563983933305315077922237,3723878398533656487157964774846,10794834846150292915297037800674564365531323839,112692023440327360530429174298585885854037240824905744047939008,85508105368150104151647735891403807691071281012162,4549891071638355204385110300131858758770990531,110356576607101797107680383093341082296983585299908,270821817014423909278981573,1034939117892725418833368810194036250274109636577760385836890705523338491281794611012729675263]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3667597890930896004057670153877511042693384067894163088345078406163027997271227525573903490837277682105178371484785007549158519142868330048905675806264895041658244132171388639418157869905369767460122177823539267838754265045711310306407868482222658745763861567957022061472487208418028103664795382004148784179998278418596354636140234284850859207204737353223793735456027453949150971863903567067557739094635542980422725968436030872941690504363897058984936674888697700121778360106954983691859918236310824802290903232189581704519332645267951556988723236231994902774553139001923410666856785028294465283023743449744506069358827029173356171499082365703131290734138941693805425066984696903058285356477716888585033515408166378516333711917070565672036164969310992582637737014184804161797775499874974217144603620362415843227883542858152073790318081723815412553639150299176237172523007134945287717218000505604664118146096742097623458802734734091527716154616505712311437944797347985995859445464174250346345093309563513170057590632100800131963310045718854376382240105931175764743459483571226908544877023458276583748189930674030011351435594332317397134122620263383257066363229592786700445639530033885712640081479186146981304967381493070681749768122177522504297171070922876035314409139522337881262942949239633190456906922031576485535124506777289151473334792531579637978116242724286714422970363386675351807342473233418395045176451501282459575288550723220923831078706299722990937690241205177727361786659860882367754628455399153750045181852378489380608772697900357088341541469888524303975172371084662798965258176482254045482362317750913117737380084253098998511607922875605096266025554896605132673109099107178981373849452174255939308083088046992443762125862877371646261312310114746200554409892108053495102716083295965563136000500718471287929438556691741572697874923345167210532471344384880907398220871208906955206994822461006025352709552330169868494757364376542242139744264498278224757590089586932890232667723640604057540540110405539626899598032149363546629521615893896788638648368283778813212134101596220733872310248657371051752913521513349658066944775847996791350575529795852165998249514021417514024373542208908047689695000337239257655802623178218321476329490526641918784148186197613025852603834377880978994873162764169669470981048982156643754460673740715472125166745522042259079448221066799582937744570347738713115781634713948986139783890548680804828324873558302103789216467676667505510370293085801184911953376710384104422821895663074415719116124216449419626895104191468700655242736610620925991188326540256128101734900988018805210700767578737275573737580797427822036797285860834991863420377518375332699117814918549399482394636753466642793186566497242207377999981024706318097865042303248919602847224635074104113919976218190232240951516498262183549089336702049174825639476529596872370179541625850812684663227540808102993803793977118174143092447451274013471456896796936677426298339364404505131598945507715830255149147782541267772377636482350614272240976526616326356424571495568068031041301)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [290175256731939309750328835,206045836910182513462446967124145249803,32291636445128713828308099138690578,200727545178482882498184913062191373844,270828900564168013277077014,148887572540094869322077741347618889241,26726716547044971094636470715650660707761781605117714703496914059447901723,289788985546274739647263435732494720542,372204042496676520563914927684375879200,532823310091858198616235805439673579205259035723013672,186110093954344251593187311204833435193,3763492480381030438511077400138,81853013044958110887408813549096219382021146811984,2341300876746955265890076960502016124558935,244591987919674398055284643812219461208,1568523756239809889545805217373365587936500369877737053,4912455596463658589289255050850,8337787506283837963453688691096369794878494285232850706022,289786876145964189709578563828674338414,289791500535351403258168309819045748336,3308021213146746176319655452275,923173056023182696494970611871860140730296638715531011385845096058,30506001937267399659755852475965051,40242766921589124326005875112582783,2700641054682354472169749980358863191678592,310729504999183520816438913,148883353164984954751981763223150698116,3367464108536527704703445376653,18174069087049725825376173947100814,18173989810528998058725309367459471,148887571985438482550231238491091771025,148881324527862015463384864072644435602,18173989809320810216975414136675987,148882704127877638341214017085684063892,18174237467452710618726633237126805,18174158218735063220030781166231190,148882704127877638341214017085684620951,18173989821410068377084111966445208,148883353244240922560115251686221815449,904014768535905965656997872946021487549635645998898842,148881973961111354994607391293446430363,148882704197230085835226601733584199324,148881973961122235326983922956018785949,18173989831081770226034708812439198,18174237446897577484368374709919391,148881324517956077297462592612149534369,9991338259553015624027530063710002056175820451,148887571985438482402657285897925664420,148883353244240921379397510383740165797,148881973961111353518759759210120519334,148881324498142991744578465697429200551,148881324527853552687427592295008083624,1219686989704712047842863706073769573621417,148881324517956077002242623239541235370,1219686991084084310302183490849994644397739,18174069087049283049475206436921004,838165350719608974513732863818880672835628717815471789,148881973961131908209244328291726040751,110353365299793207562301434872272093099240833949360,148883353164984956522833156704813489842,904014768535905965656348499111760393554946786347720371,1219686989704712047842863706073769573916340,148881973961111353961553685568303570614,148881973961131906438392934810063249081,904014768535905976956815120240121893579717368282029756,148881892861231858511151365459758292669,148883353214530362059987982857672072895,148881973961111353813979732981580046016,148883353333372604207944890176476815041,148881973961107727184094841680779550403,1219686989704712069604709086795409537146564,354246563187936337726579473214343552710,148883353333372605388608579478210322123,270827868771628525286334157,148881973961131906438410949208572731086,337644114427979948865178226861275487962,2983762629450863404285775715065275817664225,1406950368939949107073995426726954530306998999320305382,291386101589495114850377447,148881973961131908209388452277237096169,148883353234337402688536052857549496044,310730685590804238227742446,289791906470754029510015992413751484145,148887572312264330231284818865418346226,2765985239314698719505416829500784567000826,18175148697718461636544131926204155,286548478930810848718233340,301058688738050457845374717,270832001274538840797093633,1882543288761963435719715287893502483105972871659586613566026213264426843829804802,126335341539639333464110657636788211306244867792741048088447566006305590556647581307477763,15421794621538004195796694912229281009946846912107517436337815495659289971348580966148,2177956038706212369445012562756359015636741,265865153618438812971527464344913190662,265863774246228339085659877033915195143,265863774256133066406940950192598818569,265863774256133063750609803578423385866,265863774256133066406976987785710804747,180793181891976419831184913866160348940,2177956038706549107274160345086417825177357,180793181891976424406265714104699461390,2177956038706549129034825440432110743068431,2177967338442587493692787294867024480050960,2177956038138334626822400626149235326721809,11230812838991338433845707429960923726497809142099982294802,1366734840804053956537292051786639048023827,2177956038625360047737667965137433662070548,3723877189607818858133502336789,34888101789465955160890588653887255,19224462071392948921565136079762061259644083992,5492981886959093302092308662861460023076864307971636698905,670530014739689067980993253628487552199128679295590170,17841908446492266296946108219434276113103724315,99392103014347644648305386018634149334039899938588,200727545178449032575217684648743706397,670546459621762843415251594724648090389211806520319776,10544766670267956108799693329578720582866604016195443629859,110285931929277190152274815028013667615226920269425665951407908,658281773589270971680203453654541615000804305920155759092718214950,707647312386784026929809671232362173260572927453312197915461558056,22124517204281469781004442167215627727972867881,2177956038706242080005660246040358236462891,17841908436521676728508553313536713419896921901,4991683760158766779976407326510,2765985239720346920039897957614006080773935,148881324616985234925625114135464517429,204715715824816203021845010916611596088,37159741609703309695206128017841978,310730685897117182609858363,11182284813075913445114965830605170196969314555949803380541,904014768535905976955435906483554298725514883736280895,30506011848043778158188784126795584,26287161677905389708484789324062529,148882704207133605706607633378264227650,36997412994932236667391087615385411,2177956038625360047737668055202829139713861,20771406056040435539301661093666630,20771406056040435539284064612654919,170161386959056368887202855352032829256,1287150347995660290856018258656257228931070872035696457,170159358411074784424060115379331014474,148889195430014716707617506358107053899,20771406056039402395512951777795917,170159358411079620570186539055184879438,170161386959056368592072964571189485391,20203666984460674745081996927573840,170161386959056369625216737890026921809,18174950605552692354797264937426772,170159358411080828167660399001265512277,2765980586773324557055008603420578835472216,2700646372324583613534723509763070252556121,26616194235805740656719478764760152185270691758580639020963787877126643560,329668097495404599686551601277010190191,334985658515651581064638081550093655920,1219686989704712049051789525688394184892275,4912447133983029388669789577076,40242836255903469112285819234066293,329669314608361219262993334145736154999,9991675814341574103911415197468479843557711738,4536115777825301100790985236347,18174296868018282717125833158303613,148883921320069671920802450047618555776,29856905399157844589162622336016257,86382728520925074688283065276207527132516436071140097272586114,270827278331702978504826755,2700646372324643034656461634063668217257860,200236920508132952966687878500989401921755034951557,6155190601164377089560262870056494923940076020519360536454,7405826668992391340346961985551715038307922560545332502408,148887572223122971421496102340701200265,296220624276350506323943306,296222690311686761793724299,18174069087054448768390173229850508,270832001382625231853985677,270832000265732524266102670,310730980738770990231723919,310726996187937504695951248,18174306771538597036205627611291537,303476245229387730981494674,303475064637767013570191251,2744207168237486091381624812158857279184788,148883921072444186625376514422814056341,5492844194870621592198575825620727367527556858027824193430,2896632391071218660068903883094225931280279,356251277038491802854410932019820306328,353592821046921971108603317899259617177,356915890858033840076922304731375837082,348940522883324344839499462369693769627,354257434866464008331114690610815147932,343623610900184681347884234128572391325,346282066891754513093691848249133080478,148883921379490793806482706441554010015,6155172605324702005524951871665631437128546437574364045216,2700646372324583613534575935810480576143265,6155172605324702005524951871665631437128546437574364045218,670508456653803694980827389323060695142910816281534371,334985658654310538199737500442068787108,2765985239720465767125128160952858207854501,303473440657617243545280422,148887572213249678827549997147349852071,22658951085119932716028367703638635280600145832,18174069087054006046532404737482665,2902076906426459421349584426314167268515754,1219686989704712059933302529878376139726763,148883921072444186920596477200500039596,148883921379490793806500720839795056557,18174296898246003090087237704392622,18174069087054448750375774720368559,148891304978905875176866860724834934704,148883921359683753177862554652208832433,16414568153110109494320757405511083264777920434,148883840111203094799856434262087999411,1219686991570862140792775330312296424546228,2896632391071258278985273997911180696428470,18174296903081706368550151912726455,148883840190431257314102757457390903224,334985658654300863398565336083325788089,1219686991570941368955289594649889968496570,148887572213249678827549975153358970811,1219686991570862140792775330329888610590652,18174158218737277189662579330654141,16414568153110109494311082604753256668822544318,170159358411074783243180202703453167551,19554461479820302025927930122608576,329668746621643598335174529711212601281,303475064637628474836656066,1219686991651952165126124681667707423989699,148883921072444186625178347243116732356,1640340122051882733094909267730351572892283284394221509,148883839942805770985533035319877476294,1219686991570862140792775312293496378662855,18174306771538596982153633573806024,2744207168237595030102868316338601302433737,2765975268482028601441229893607150009589706,18174296868018282591000852457070539,1219686991652130428491781956580076501868492,148883840111203094799856432062527741901,148881324616999744101657975323121164238,134468142310274029293488289920394442303501203677135,148883921320069671920802443453770244048,18174940631905824673532203854995409,81848641581622140194547509480505538065395198566354,337644682335448849341062666308194541523,200237054443295176090531360490808457145699382206421,18174544491093253351888217673605078,1219686991651902647524553266456709579710423,1219686991570773009109946584760920574566360,9991675835612386488521141982198936145798373337,1366722876859398409395755110967305505742810,2902076906426142500235718466088081782054875,253319933397821602176672638718560684025439519521359465072525141378427699437532,9991937232294204471963973874873670310357376989,24737584549196857559922940531622216494306102613660990591434455981861478366,16414568153110109494320757405511103056524517343,148887572223138692031997665995469627360,110354034594375060831324804655885539711893884018658,148883840111203094799730313680775323619,368613913535854600467935147909116620725506558285917669291328643044,81848373858303674526465640711863371934591122251749,41525867021106561452480116234723470011120528019867433536159299835017666534,9991675834948502736640056048900411905355816936,148883921359683753177970647645704462313,2700641054033148995333490827011517296549866,13535751989909665781614124554925582394428090373450743816171,165507060425836040168754180396694904812,1128501420386744573081240333664221869404789807176065007,18174990124116264383980832544792560,148881973961131906881132806977601314802,670508456653803695645685281201833195288528279499284467,285799435537612702230394084892914163700,9991675834947772490638356780469522956144123893,904014768535905976956166003867164792436091829741428727,1366722876859398409395755201039298053152760,170161386959056369477642787499373764601,40242836246231324289216501672091642,1219686989704712049051789525688398748295163,148883840190431257314030693265477771260,20203666984460674582934814666530813,2482854357677846598940370086144153018048511]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1292935190038697161979663356008452885036169417858924311467720914316381305098317600744891201721283017015301420873106423903533688592261161263779889406379474017023571133489858423045016066158495975642918820313277698618470362538427033394877596413987079921113819129457250985823714473065880862975180076893185118924035085580050092192372924685072405675914653602451557627497722875225312764112877532063611898401672887703338014705124612020430078308751565222518889156270137309851679282754018331982649263647701775888502770778457729322705263607160519639336035000045125639245675591918143987069115896514219730457340843184063028299968856429901581973087947074802043430996462766883500842996912735111351270019457062767156808682141438059478865444808559571735188877471068992613186521744884781033871355109939732383659676515516022421239288914713013803822576095554699639335265806971082946826314502882448459269194263112919947739139198074616241990119844268306803337994505546877760510401490560165753620151995539475969730701375423946771980509565178384189736275618469501321258587863165042021590422666749894069137099616601009363875792377648667350142191487120426241305070678619610393022343896659656523451902405796904867960051297510198469642213980200349940613583607246026411603018272652431720464785517759874089292629846493137272869917869426898491934312242343064757725929159051695029231134076327119142346560768847996393341692370792476001088194828989456594862818659078667790601831750100358105861703696203376972197373191371931454811706052677527987611022937464244798567740207455067272980277618587696421401343451961156341168385508320623450723663348605907413425975019533411291759586666031945161862455130603845096145090890115691796003422431593598556827290122988827709492012377113932269817343443157466672692949240325215372368693876570261044750831326031840961806099766547766213891504861690426793758159162063117038571551015076645271782509159161962809445183415324728565901961914692851165906256747921172445844891153034965232493996319124270702633884498902189180376146006159345738481383704997344475270837549831290612855025497662754597463610192147011881295095928043195765098119664759988349524914298110920582345628268015994626448108351745473699924424653225747514348928464862284744024087770317481847574267050221026822709277236917448125003150073850586797392870804403526009439452060414097612370631145042399721555281639957376157732778905445719297451572480394853460318519882008296021284738867410892910386946535580242824698473122368698300894747119117121210530812072963100373084511570020009439458523377210093842880931384747208605390507907800531719227769277234634061176177613428576232058876750650181749588888899132535969848427902396739632142800373577417098583438110347466386386207347991611315497935725761028759182677800988478361009239991553524902911907206803092792257620292489402526966444218852310134431928906829518005879141232395033645158815800660805512163325059725466688491365575720583796367170489061813344953008212189121681276012763277828762384061901140661033007024726079379099637415414630942475921302753925324255155650703996402074659022266788818331565252710560532290650154696980878148805640616886287321351920794244553567356052121049198838626233942719146248167179939906841639907515324125007799448727281766014025800742815296505611094737505132307617024362349548214302669898325633265107751477845874802731920512046382110488751414549099935370571709742267638881101525543358184914678807749317335039458574210629420747639545405955445125074263178008672752938036537960927731014166334982569582003818254722849895220129061454085621628793234794115445746912068627922640962986527002298592443294398472262933858553352387098177744800966129920782847028182958793310887363727023448933931253640130017629449736124443327718691401564321377302204848571998213662581852386793314960663452462184811335800902553284481090384168307909350196134608834942148468889058911540355426689980565672537418665973124134300609787095291324213131037817870412600090670671532864748740829304590938782058904148934562893175670202925928342082528184304317065875319863497129241432554921891081367458274289121025829229779872170196930455002288929253273686662419597356835593131838159364663283289109389255392188843257098325894651795178163690313246985522507794126627152456596099543781267676839322271981974615756)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [30506001942105611479235611560026112,154873235498753228043850359433458884609,3644646609242095424266218807299,904014768535905978285393999652081698357567018561380362,29856964829951874786151188919525387,18174296868018282591000848161611791,2727337936009924998762084981704440762580114868249968691454189238538631332774387740,5796780208520611273451651532735247285956953493068006567891200756686881,110353365299793208698284732522108448557673186861092,18175099149891826179538136529903653,148890412206203279415075193042462318630,18175099149889169848391522354470951,18175099149891826215575729641889832,148890412235913840800754360581580922921,19554461455638390766052288844275756,18175099149889612570161313541824558,1219710257036606183839483781207043854344239,18175089245164504898464977846280242,1219710256955605309323588735814328478867507,1287143771238373969560217180715487998406516067701104692,18174455373913844426305529383886901,18174465227865691347953906572599350,148890412542962869227952868794189750328,160190148581327527189807303707926732857,148889844328460656803138585918773403706,1219635812479594637114151798023452954468412,13462111373406772245992740414110354234486895148793336438845,148890331353881572070477574117108752446,79950660788554818215780631601413007709959666723813753274605632,1312277697178215279978695418024215112589378,148890331353881572070567639512586395715,148890412235913840062758477041683144772,10544239863963004554614819443069395356162150093630504181829,12873633073287180128859430174791954842863242485344290054217,1301388661518053170276700155483570634760266,1219710257036734929603865329287340025716811,160190148274315975020168802464099213389,148885219146658818118404098240689872978,5492981886959182548629245751214342448633338572685531258971,148890412226026035784148362449625030748,88065465325043782235396957316111217697323457224800,170160737921949053066730899773741604962,270830229162067088552370277,18174772330094676587540592502251622,148887734928117456717892361950438924392,1882543288761963435719715287893497733047223790614394989954254611680849128864194665,3186817240631156362672509960388113100024031365057014676973252888188668185928999019,148891304978864766828771235919938592877,2218619480468670040531451519091,124238166344570713647214692787538424323976987287669,29857420399141067405472844320514167,1882543288761963402806008457286062957439176010147110798952768128700429598051115139,364227619301820710542171765823240544388,19554600181095744274464558539612294,19554600176258859485512440505311367,20771574470292457477763648209690762,157122176235534791809018858957867838003926414041227,170160738001214694790214556671514386572,20771574453364987282055184934903949,20203667001391982512197085214810254,20771574463038902560075873161453711,20203666984461855390728297011093648,10750222462728101974184216383067145001358598292,165508440055581570640315804119492206741,160190148581349288149942433004770435223,165508440075388611120749485155691143320,165508440015967489235051231968050028697,20203666984461855030378761687146650,19554540745463206407450327484735643,165508440015967489382625184557726441628,170161387127459741610647237316708409501,20203666997763433877619176849285278,1393962083348170010315050716168475100225695,37159741609703752417063897047081122,270825211647782398479245475,13069792502518013902740597762417923812111283055726625398951,81848373858308327148999163018448707330416373244073,18174277081533967967105596592529579,29856974738309073029344614770057388,2341291573367949163201618596371798473023661,165508439936701845297958145467777163438,148890331274650989786040478039085162674,2765980585394081065746921490130785481924788,18175089245164504466119413618712764,2983762629450863404285775715071872887431357,6008083002593415592580020480640779465481485846098987720895,3723874771756359779454096285889,28337477643101929251021,200727545178490135020066913912680292558,24978190468159685070516973583741524872899338447,126335341539639330371966524720982588804531153012842171166247378036752626792963297232658640,18175148663864406238298057375752401,9991675835612386488521140358813380272231555282,20203498587137155515551626485047508,1219686991651823381883862890577309847036118,1393956766030469292271810778879603984605401,170161387127468204091258432326779019482,353594363599439083206690179801586671837,148883921320069671920586270668435005662,1364963618170541126348864722615003573346103594309918943,9759602146309052483056698512396168157107048912509893353697,1312277696691457272249047714497374148108516,6155223529892392382809165882186791239342750868294020899045,368633198533459291338150871301175367932540833247407255659074396446,3249047147925480955278483623274122880837159015428910364904772273054055,126335341695279282907729433994213872882550354489417512557663556508746285380616445193462120,160190148581349288149942479191775650166,15057470097308568571005979429777348683084655592063773267242682335464116410105815638427,14117646546336618962276617950437790,573440552903103479150972349957030050805703858993278638501584890376986490151214889034226636866908050596255,223993091279542252786541598703341380000,57537541106415162466704548209553614118943353748425527163053135656439095714,1793605918964692301988555694147072671817965804518009817843481697801303202179588532,11196286367359551230417032917624853362994323895,44998728387138976260535092567809634895849641367157362340766146,124842764724133692343496755286706249850570235875632337386813440786607286668081720224489939,26616261635672609743868463640369246764144280943074030218642579006996095466,15239595303237429976684824884186017687855649125394653163777079908546475854385662501363,82576759099428951715547055508454849009443463189796383634887863605397053120605641018380420546969051647]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1221999675511776983827211509013113717105053684035088343233281011601981857428323488301760551072554363957926235890565081409837262996804505401996641557060540583234378788375514173089524448692928143130042554366409747907893165836263930741787922415739197868624256915625468314916176144388022807786497732159957996362764270632132918980802867649248614540862412571204985723545644258355897256785114111449225786883975274572250229904363731509557329466408415708035687438372754094798563425036871712270250059639340941743164751249053422255578116649071693434617400956122426363482564330649057877176229390488329462726079482327257105785441675868453728652404887817789467267878569322251450122674073468974195872814843636317242997659266058916913169567720380974635676005071425317217340251224725037277398751552458679557851683828657269635414392011899196560671753642335827591363428114498899968921796163605204704461154184223079321833715061050833521459609570602481515249281518376331043650319548686390240751692304440125160471229797339214155142471368870717950253370337212303695408063491743675106255555797251742023967926170800970790913206226805257089456991281706329401422383771401736857387204726227535348399995585526043952765629793471644785835803316648518405983793369869372604210142463073443667793631571023938128010895844832859967784204992385244817607604003349197716122611856895794139331131665726414481920606195696462192632520811989625419115980133634923233172662539484771442319494378696835160494439979972244577547149678666311556894059442955885324872464262289621210276829002906968038471224075563815886598444611708398879326896726119062190004596122726769161040336319753788866618845082767108197380125442600063741846277573442652726593290516121113863509158571012892619689153886258142594141116782605262936258023485877169843906291724015836641410441081334042637104551852074994894966573575314705602297244214969290047036491019231599579637386502292250130437807128257832055937282200738232113085801257628120169485939517003998673165122298845488976884138759293669815310100536341250833728846852976720638608148102129655405238819780944102277355132190490183174058373508938564051924466433293757089346943414577725381746078273058904626899942106198562263490566475423771721339492837926226338929675785984651409393589302606319418363542066887033162035978900170906818890009170062944758060619735649812577332474799265841145061082492330052755459738046001931268418351366115523434242895925005587020762297113053082489553349993903586914525105815126322401958731431063025382046328321665679209831521874577758273445947636709984515757752639997678236735585951865428971770119336136033208997566637570790973871326789156793762075155498525824328182707687275173474131906514028638286702086145754755854114313073645517798488376161118890811410831316416002377174907726748225316046278478775188447863234669445715866047753081628602263700056294799572011716266114729506180348031479428560604534790890100722123968907496064167880737568243094661267230730314942756522724610195390398741117096633969404207630507906180852630559605173248587318692150755958394897618490061654239742416546241337061857928168137871208848164075933445917609043352439976649468641513092373513833618436641695062630303708407350517836400699337581329639410569810930636024763822934218161604934472486285394224781253293157400101938508203151251271776766278368829980674021828283444549298719079813730)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [86378756292471092157574413303906296229901816696414490776347347,18174772330091134812678440268341973,11230848761240216281696663371814770127244933988777875350234,48615614190648139181087291993674022856738473516353369358213855,2373958682458459794777620577196360282546915,1723345525675856762933772133092,8478221264719350075082127985779405965030480614049287634474642528298092450235002461942147664945950,23729212543667171239713838028473349087654126393,110353365299793208698284732522108448557673187648317,1219687659916655019925537377037240919925576,1882543290307995108331443579195962353523952680687319509910329916822286107756569521,904014768535905965656997872946021487549635637677237172,18175089276596871590619065593897909,19554461479821335043596057857500086,204719286172666702790916339971197281207,204719286172655822458179520338435122104,2373971975630813942636124911092539395056569,148881324616981608148166270247940400058,1677060392326386597688444959241200665764795,1219686989055367931396267478199284428710844,3644646609242095422067195552701,160190148521906405303658602583732790206,204719286172631642318383701467625300927,1677060392326485659487956181473003286864832,2373958680349059484226502282673951673557953,2373975298701090625150727584878408515593154,4516285765982921018704706905027,1034939118742665312974275561947635468163989571524487527349236569332178906328443450793595610052,285799435537611493009426565084386632645,11419293819344938571666186062771265907360015302,13462171242725709862165185206446055797218711322232916190151,166621535421208633587507900709101343543229116064712,112692023440329919005733717269514177335240255761858572356953033,5787373706577590111326227486473867693196664327200852812746,332926994141836547700449826868217866525892928090900821095059966953526571148235,218944820214664615836452949021875902041387058586354607380176290898858237961164,148890412235929556393579309827633980365,137756521043303780893706095417995833647783791928270,165507060425827577688016805417186698193,1616390129523970519620650830567774313568424332565259218,1219686991652130428491781974594472326767572,164842446318984300246700447406671012822,1751962353288587260829603259106066297044088906614231282943884706121982571175788405972703650777,3208602284580836142262257441814116461110867045437778690307821094609885,270820784285071927924761566,270820784285067529878250463,303082807333713043965276462237404636128,270830228279321978632152034,4674732419752592854428772770787,270831410690526693241922532,270829344691232428930835429,284130627831951968170288102,288966331110513843794027495,37159692092101738279995128829944808,301055589559020044348040169,270831115578645912861549546,279294924481435857433404396,2482849040035676900459422639515765861262318,2989189200309805771679269397730038926025711,3054523414758625956664237322356938422625264,303082807333721508657821486087108043762,24978152354540261094476451145621658845753844723,303082807333722715075604522215118480373,670546459621762834774782834376597408599036918350947318,85507971541894858984926984672229012195700694819831,1370951390824776973459940044251897120029848612609860600,110281616394890962188418744148484389423177663688014541332095993,11230833793636439074977086910553145987289220238837790385147,1370952487040207952431251189581664530332706800583189500,160190148710119230456361904262135161853,2744202515533852652102888666407002125378558,270830820394626169214084095]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2147542828553805317282524871546455089136603306164514290542735269965404323626171613364027471436005753279364029312671482062700212036852371062571110921339098948967175043063464381954607900807990691921220110000013121967276060715759275164457174901581858865982018626641842300489880728274831600401816415128768726379645417151036492329259070112662902566349796619836257266608185642696074850837676830889940709858776385695323446873376336631570538894291035047262567757601301798138082916256223722301176374255010043971046224971049440504856079663605667854123984542377019685575626360397570341937285212489902492936286276057565261522717097985133256484805150464123966847354029145708734756130426805480090912363510239926522434197425246060530707433778564962163168318330350551039257470418623308427740370564635251977673061812764029636785264748299321541365660903534551753965036215951974118009784330219674152769164433306148024114164797350898365490014194256207205598576304728946323267809756953597855910153998655146333449355068819944118041470834765264473056932040665696148092261523405444057115673990590356270923482725964613650890556329391112142284042124464794517231346571239690481776867130157471271660156713771696106409388001302432399059963009332609279156043953149406151604060356551402379147412757746255992258361264975196788133971314019216118405912085222608964827570187343792195564452700568578762276697295332176794788175492049512962278644658925313500030161049073818848460728790126873833833966710673135644513839664181438054919472337377777316495242761173045525867384361831342165776264931592968543295391123500028225916199896796220527099609031520473572048025855206699693861944483187553083144491861903111735051237000032765254697394802804648374784351356625911160608846455337773646504612569639204699838411545091688148381329922343682545345381481403411254281785714136096360008210987400472739537699447806251038974025301900104300570126486225370866976417635222325331107634252846222092358828757414707943036448281563041274100662085613373217092645730681673463302893141020988191799425457218594420520525693696851523155269965411934232726075650982224111654504894336116219781748702727580788882008353123193841791671423168557488926149208828305340484406975140926787153661527910638117548895806068107498934672889758932307517266641371161896029966041762125426887014998860237472028695648096952564277809791127166418145068360222490630783091307813905191582063905240695108454363555365776605913008283699537291911340632010388011444946001551817573418778521213632872329236848977213672947656238951386433589560889650078204473347600999577933833670779887272148988627635549548586531231508797480253955527178371996058511335970076857027889185347009843259794070479088657569162090754290259052054881422679341008472293862872458554483725793568665268362167592212039371359270489829094737082483985157503499450708452178199640184046961493895793377844195701296028708956158286536022569376455635490272018951597217392737523702670864834461153718292541441356686653023936352208337071546273623813008011215155875902341300075729815501)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [270828458058463229784630272,276877072806177801528157185,148887816057774011115096592342642598914,270830229162067088015369219,291384182857726133738415108,303082807333722715370752427393934435333,303082807333721507921753290538391708678,2744207168237595030100359541000428404876296,156867078601801398818473946518082823177,3060322583536477387186197337434036978041840323920010836711051632256010,1295944142186905431603170056897534656685067,372204042367918659545220689691314234380,11230812838991338433823771435740260352045364571527159489550,1366734840804053956536848591323131523081231,81852745294454275385398324932259042436804262536211,2482865656764937012134559105116954301834261,79950660788543856864292214548079707019530096078121477576172566,19224462071390352753288932156538312012989998103,1406950368939949107073995426723320669208317021259277336,303082807333722707549314925743111939098,18174772330090692090820670165361692,160190148442678242789196106607123375133,334985658654300862217757417231958156318,20203666984457722455256905476744223,1366722876859121089064814404904552021369889,218944820214664615836134177971639083801046911087082778394731391358235674354722,6155223529892392382807169768434484026880801789229081797667,9759602141558726135934934360794201561597556899559143613478,112692023440327360530429174298585885845574021587283667052930087,160190148264412453672147472215253197867,1751962353288587254496781478452869687217192531457612716123028311024187992880914570536284595244,11230848761240216281696661100006619063047191445875860972589,44997232491877288824026453710400692802655248311442768658539566,16414568165741589141521971372430484164742390832,2003747418876259891016957739738534277063729,270827720116710867018458164,170161386959056368592018892784332186677,1219699622968924134406188945036630335431753,13738614890093280624834095262540862567100490840,8239366564653942637493809243300221730473093699334138504357,682522370751549866031102264213521499286257255821878505,15421794621538004317136200969095056464090900039716541314475162459624337940654478960080,92002769728174424139923493229936822865649962267968637710542290,18174752478314347638485596091459027,5493125576687540903543879650579147573426729242761271584213,11230878688409110080343131420192559382326603051942889792983,148889113448568362586084776491663271387,1034939118742665312976373989426092823360928165974496710912729881395752435302433326557141509605,8478221260739914243903359352981600545983842991906630207436239855577559954762033828237950312359414,3249057020952506039618538648773059913464218995534230403043542696764927]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 319935320553799227440968085824970404356940307439519826870204981587268361592002359977996492763706381290186155139101959332454052114198169480937850781590656916637366532773981627164918973843320975063579283210817694007945638711787765473757036202435453716280165277051516090224158497262477435960664472584266097491143947341797589219706571351058063123545713244557298969929611585742351685348649694681464369727442160526952875989975215076622837700374489284754508070302853985844903667797911613276314871603511280651952337485418257605006963313748929441908955863582330108324156787647346243213728101244113728398723962558788668920365986296831031850394842022059490089755857335296472660817508820058458217068089118189395022768337945293851173852696935299144426563339741915103821110959718607345024652937711611661630739345606339251048452195435760535485014278235600456529984413868900764505264635380671497918696046286924564190533492052053500005104822322576893326145030576525439706677316519097525723645563397574397641912315236473661565869005527247467297124578215847980025423333966782738343700996286868506057067495237301870286073676257650978026257521144208479074896818275242329170629365942318609824617556467878845640869616571364973845418505034671460927281177977730987048923389287107845752273773502788384266863621889238111473135601179154132821064398099629842354826217298225277696144911405690978382741535600023483819740793814896704358880533652348890391236233958628454281091144470047431662050990939697360860780750528401357969612602643876419938421603929299324134136968969859079598994906554723626476042377112512496733407975242333036530381995954832525876818773119268775141854723588797456476164077889083483961952051974669626851628888441340273859534740613346124239821796693400062845750244840998862777623026845293324082111481518497166725730309261314904263656168420520520516203130745416208899132447819064554553391053137597154791238087095057272133485702654596185780191816058593400512743877757352402387408016813431180198669899809649518264473926574616906632047336223826030565110597075632134049726551899441527617016489712572154714203601237890754096916441323698083117506746740155351559179627856383194633992162867366328410132161221168154391395926963870220775234152617214917177830939200941775471793444089116489193557502616213215297728141982701178632447708540097656766712841211841787630233170889171768809683694302966899555059106482873490605094115016455981737036429098538143289101505365954454062263191963030590496466055971493287446289853374133220750208917394882170954910327150518296299735207935974697525721650115654335994320383245088974490091278334018016086728627912828414892936642917537270587164453489935467710894991075448260775828955530073362754715954188812892498819399728562524972189841235576120561601434896284387192987201395254356762695359739135055768056062005399820343106459553766567580351107713650589819717899819929275982234028967048206029343335828399617619404446163390711902295067582587545445128025843741453698004346225813675782324710402028412271731537632026935675593452171297422)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [18174752507328567309236696284407340,244598073593291025875800534656191080033,1882543288761963417619165157360236384776721196254460609677139870365803260978243170,15421794640535475807616915237999900755212112803743420213152417453418710978348957410917,310729504999031780694566538,5796994124113406309238284522845008698651325339965159510488517790967438,20203498587137155479415069808731791,229802647553950612502339496748075106120918308408635184954121104701107254437520,1197903489426217458056217950424654607533956023157796287085368467263313364855811163624625514129,8478221253777206430977942834303127240653554751844531159245390891559150210216976650704524050278035,568963797081644035164133108218911999117945471191259424386970307487644011792237676005861601816750468474516,55317535860915013011168732282241113922898632202557597107752721955210377861449210040866386115631585235509885118101,8337491192678451490109568988785064757697290749958748251834,3231265118310143095683117614841633684307608323289487833013022397287775237179287353,50579057551864787911709077156103492886093380593434758929048845288507647803,7405688983846141763213612167780093770371311959004233869123,1882543288761963402806008457247150476166774868665114619990722125566527173413676913,4660951425692827915685266658648253241489078188780127814136529668141428151683426532385982727650100466939963250,1882543288761963402806008457247150476166704087937330448624423451252511364125665166,1882543291191418640720635743987611103895411938601061458373526838094996421071710183,126335341695266617815997769629695211506626281853230406146867195496906518703919434995705855]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2583872585283527576655103648846958579952251772965814358256576800268761624339262020483920208967765706898947095277001825358509006061079450506469899604460420746867584275351104095489764472865940362749086996374455042300134586577959418665958679930231550367996730564483859630682380431261179731101905162559618616375677404005457370739048522186284686458749766952206833079667128022096931317397218757452279210423399115626346842859544580353816710386954422156365862716802589233547662589483002926664801285919911666347183682573335928744221109670769745374532382976501029662436148513771120434491725266383565091859648009145483563327828888484312494497530961513958080452917089141089702389313274730681663442311833217668842214839382154596260328671159042222684511649673549415883716654465897955116350812345533750829017139575996367104623012243975587358769463708878368999237608225558381660176012303069201429169920414791673195843646691969382043085932952358403621335948853919875888125684325808985612086576915341097589099928670526929478919600499420230614633114904936781968926096950104041474797945995469225106576412498664962765260737548699082308149326868963880870363072180418571205012022794114914097971112295247165343791981233704675430296526273183199909056880023216514610555515058222605738545242315709383318431969580861337066953441784013136854049200952365327481514465005840802959559854395534532997166837279566976158311907279564318673412961672918197175997395678883277811174125895286702633978767068256500150422068694498591032023057481121750387798714670475198247357844615663305562363610020845474904870105562575697892312475124429060731301906812372796328189892965005185674919048539943577723794451040508864757871120408886292229356034734758760343686056628089256489525515696715566016359698430626638345855890310856402096758285120697847775986935235476860585510411193088229545666052693257483053313166300975313725570441985684379668009275099907223114087787160309272211717348670389641937621886155743003944944759005115367912686060300169156544892691913914990260502958012992439314836256536504292561134653079827218899986917063946548179646096579586570744120386936043372760483143858687485693884463417759699440829172329536824941189185607978047049658963416924714784842664883561785256506938241590395577354745075865947255216049717083623783397174560073815232693067555822355092999115932886331656060004206687432488325218949295064986370235283304442663526791879041411425952004370284221152859660327773087216176141490607129996466051781132480774498398943725782404225794724463750867299494789922799772688496656200295676900130160294470729430722043326243715319460091074340002125453352287263806443062875065156312791503459541711000584904165681239400660963321714926410685873746955181599885184583540365419227963601703831181576210255790686978560559042854057648827773314821886041523555489649356723893629626764524847936373513140734793482151502806889330354442906826240588394846519917)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [229802647553950610694092829253802548360193370109537408276397014686546270464003,4660951425692827915685266658648253241489078188780128034815887552829423753290826261800359270691476971525875741,1034939117892725411596363151976995913920224765832890327916945084948985212547980413505357588638,8478221253777206571797406940995550526834481281703037566290169618031351845777641553732378178988309,8263886486362586442917522317123824818538075205816014711207,229802647553950610694239957812864795475406151895614397753387938784006063106531,171958756290454268830471090121509219884703210202418609479703144588783338947720245162984432331145746095375751240375272607162935784,670530747542388665117074669230449964386521164813740522,208410738986833360437584407476245581488618137378391015053249150671917873537151302187263689908320658056843837863648662046747121268984517863929,238098672792268090853676970455802953888261510445978291933793829506980842713172438223596628407008718492379950061919715423498251037132802085233943891624778546835012669516866945919487]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 450754815794868184870034988216665242423212543316238622780758212155832779163899977366136518609765401650459349803952853977090389522818565738946504474502235431638256435728214117388185902557880963336388890158901519730461481234303790796973415398273298871152456164598766069698434533147578019971532334587149837689880571731160869495904391641223880115011113833941066101262437676701260024396848172671179863992859371902178284547798578197541781030564377958985180401835338518088615950144802376570072030136911107121967218974675167069228741702189262171244673476519208308641054295353980454715005998561383484763483748008289695257766019531109925992855377846623323334443302928435485920793518926673332589942474718630608784478516331350632235011512304675381562585956701604146215259114052853471103967950432862738012620147890536753164389597150402772050779451664919491470576710144476087592009150207426557484412733824300422815806660715140663192747768333077795407965059196575113110911671223791206013413208053310166431719414873589700666510603025223725328884661713378413982532312258332563490730629650802980548789956938900001567560100989129465214298633240222887319408050846522482047999471572332647117685147843523771928271307591035776087047693981983302268717661939012278464913156825162737803395606445714165103080790664442167616490797632423712975919977486777329663788122318462944508393005711028690200489179615016257404916483243395691646001426369352252554514479640081064443559769368761698972056145580092377591806852236708682278914961450121285491704436611637053348986385897606105539730291016879325623492167710924645496435137116893562794385348606636293185588518361588763457736927349317379401525785310331539314394622342410435197815387578236413220784846520488144237598768058309866569975074501193366970918409845971295286592798249210137354260243462479586692829470292867529887685592804015199853712157804375874065448184612304360844075873653386026452554534072818914888960467686531277760161361493848419252100379120923090694469247524977637222047843035474389670298255546512412442679436390803338561917619399838174270865320600394780094159253887186493271642785852881702305925984111481282972251769186514715720848763618515823858509497945323185871623167336692078471184947720120113325115810972263901364835343618082806851682804540518261775676608088285334441422008230563099830634262052961066208290324726695526707842557799256393169635897500605992929690152666054384675390658713386701503061980406686540328985072211189686518562123601023497984856472082697227038356031474060939264528257705654857911390717001474987918107230727592169405411273293995269658819575076236635465326242231412008940482619095361716811629250297116454455402800065460007933643400813924276858961149268308227271921803428532964443298572118594383091258864475742108)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [229802647553950610694092829253802548360207327247080139169945669435917613509469,229802647553950610694092829253802548360193370109537384097880622393962776341448,229802647553950610694092829253802548371098356830543847374583012584324616793059,15421794621538004195786821281768659695375565231519066039944103511592631805973616503801,842244645070415655495326011811522104661065208630602132271719638351017472140616485564576591571333113031679]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 190429058975697695642695045243805776804493576918830759096830366774124963317312193222982692039702150857566622986869647159523756416335654364137690545498720580999198578321364369345536630058564990693202446122037056383740245952050232194493263213468903139398073599929112531562339585406016189825391201214385653122881944044611419287852896439550260251598974056547751157612314557380269057917993889923216186763819579643800133786320629227474275808174326311257532410330988812779167350181294959412492340069460704187793708296145559869773054134418438778418888023554919033232882456104208849036113531238514295882891161141730788629136870483886112660294967681116978290839989694199728995676940131551645872666962292189156989828263110598575417929328022543408912716918302951665401587666201445716298339403586502809649896027996085392271038972613436039342179436993129781055389478672525492247373527515628771620227749178164436583978141520490799931371803522242057747045989906726426866745854886835891368176288228366059331208474451357540246417905191036043815211793476594943224992984599128660657512843595111715731462789339141532923816424802717772314257614385224964685632350992871170587059445888712304371469918284475201114342127090170327633167942975822316540001332066738241442688117173283515319867251612577487233506355718448622936039297646472134244882033907592771129968259422905653237199167612369443684043604148756066398663836716766674348596486369634179761320256154042526259652648988054951635011157706434819079236868781862189165509100809526988577473062930988088742792916442658906631294625731249348673793119632208518227180319723907930681640127789038707115829613609374226631725337930883219869077091770619135555287795676977582291929097747954424215217614941184555693025970816511148667458860061882615023116930509284010811825097677181285978875345187189362278593345110762313341105199632719412324420443286681005686660679969312823026307159455568093672437057718540086006163550459795508723406138816087216131253175506660865624123408967039082428876656610835093220047872874376650468696371162608002901476974875560646233249531209828959138021057827995663411392701600550821091705176870487633087883206751768810627633057057393974589559746595068328624274052717882612186282405727587217031671248318092501556055395369865289425666331791802524051154771038169205651118968107453458358737078800210139517273350099835787043418919188876282274703253726346233220996524414753749942463356079316295863146797094152272374088854184837614659083836073075955185148666061135803771836113821618549151085697614992786186967936081269844106344124669820499342695057513071536264282621285951911417409302348252013522172805278253271101745631777916787775494832314974357455242192967115542826873292715152903160)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28052081000238111656993753571020818891625167249699386526597109063134325790]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 31 s14 11264 (Replay.Compact.unpack 31 11264 159820644695444001155476479960141911334245899302396130936183293432161355158929300563463703681177912345172581826848827574269771111635218048836202442079783442263232218668)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967235109658369403801506013673757266150261434099759252242440 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11294
  rw [show get s15 11294 = 32566525340634699967235109658369403801506013673757266150261434099759252242440 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967235109658369403801506013673757266150261434099759252242440)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967235109658369403801506013673757266150261434099759252242440 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967235109658369403801506013673757266150261434099759252242440 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=76 ∨ z.val=96 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b48,b49,b61,b63,b65,b76,b77,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b48 : total t p u 48 = false := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b38 b48 b49 b61 b63 b65 b76 b77 b86 b112 b113 b125 b127

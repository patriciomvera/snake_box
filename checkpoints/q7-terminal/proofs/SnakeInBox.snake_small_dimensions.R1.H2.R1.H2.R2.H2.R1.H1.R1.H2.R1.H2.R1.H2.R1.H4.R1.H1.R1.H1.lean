import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 21441483431939)))) (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (leaf 42334217674757) (.fork (leaf 25839664226311) (leaf 43431850270727))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 4342031) (leaf 18143082831881)) (.fork (leaf 79715733987337) (.fork (leaf 79716807745551) (leaf 79716807745545)))) (.fork (.fork (leaf 79720028971017) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 53331750035473) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14844816416771) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4276501)) (.fork (leaf 4325653) (.fork (leaf 47832447049751) (leaf 84114854322197)))) (.fork (.fork (leaf 693273020434023940974270644232) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 51129237069845) (leaf 52229017165851)))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260127) (leaf 53330676293663)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 70925010083873) (leaf 54428308889603))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 55528894341157) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 4260135)))) (.fork (.fork (leaf 4358439) (leaf 22542605918217)) (.fork (leaf 31338833174537) (.fork (leaf 57727112241161) (leaf 57727112224777))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57728186064937) (leaf 57728185999369)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (leaf 66527500378153) (.fork (leaf 4227369) (leaf 4276521))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [24, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4358443)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4292909) (.fork (leaf 34637770743847) (leaf 34637770711055)))) (.fork (.fork (leaf 61027123585063) (leaf 96211495673895)) (.fork (leaf 61026049777679) (.fork (leaf 96210421866511) (leaf 96214716899367))))) (.fork (.fork (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (.fork (leaf 4210991) (leaf 26941189365801)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4325683)))) (.fork (.fork (leaf 4358451) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)) (.fork (leaf 4243765) (.fork (leaf 34638307680295) (leaf 30239992635415)))) (.fork (.fork (leaf 65424633258023) (leaf 34638307581975)) (.fork (leaf 65425170161703) (.fork (leaf 100609542250535) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 35738356228151) (leaf 35737953558581)))) (.fork (.fork (leaf 31339772813353) (leaf 66524279136309)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 31339772715033)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524279136297) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119913)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 34638576115739))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34638576050203) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 35738221977645) (leaf 35738221912093)))) (.fork (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 69823350956091))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148527) (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326)))) (.fork (.fork (leaf 787387293610801321311109234718) (leaf 4358463)) (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46734412128261) (leaf 802244386511814693860875452420)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 802244386511778662864833232900) (leaf 48933972287557)))) (.fork (.fork (leaf 51132995575877) (.fork (leaf 4243781) (leaf 4391237))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 807196751205625974773244248070) (.fork (leaf 44535523123271) (leaf 48934106505287)))) (.fork (.fork (leaf 52232641437767) (leaf 4260167)) (.fork (leaf 4342087) (.fork (leaf 40136939708425) (leaf 48933166964745))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933166948361) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043)))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4391243) (.fork (leaf 51132458688581) (leaf 59929625469003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 54] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 59929625468997) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))) (.fork (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117))) (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 61029271330887))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029271330831) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 69826438225999))))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 53331750412361)))) (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62128917192783) (.fork (leaf 53331750412305) (leaf 62127843434513)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 53331750395921)))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 53331750363153) (.fork (leaf 62127843385361) (leaf 62128917192721))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)) (.fork (leaf 4391251) (.fork (leaf 64327672045637) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062539150880236142612) (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044))) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 53332555800661) (leaf 66528305946709))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52232641470535) (leaf 65427317907539)) (.fork (leaf 65427317907527) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 53332690018391)) (.fork (leaf 53332287348821) (.fork (leaf 48934106603593) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 70926620958809)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52233044189211) (leaf 51133398212635)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 50033349713947)))) (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 53332555767885) (.fork (leaf 53332555767837) (leaf 53332555702301))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150))) (.fork (leaf 70927023611999) (.fork (leaf 4325727) (leaf 4342111))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391263) (leaf 70925010329693)) (.fork (leaf 53332690051105) (.fork (leaf 70925010329689) (leaf 53332690018337)))) (.fork (.fork (leaf 53332689952801) (leaf 70925010329633)) (.fork (leaf 70925010313305) (.fork (leaf 70925010313249) (leaf 53332287299617))))) (.fork (.fork (.fork (leaf 70925010280481) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4325729) (leaf 4342113)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 64, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801751228515) (.fork (leaf 876496006111077417330701516834) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 57731139264581) (leaf 64328209031237))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4358501)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262))) (.fork (leaf 4358503) (.fork (leaf 62129454243881) (leaf 66527500754985))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731273269289) (leaf 62129454227497)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (.fork (leaf 70926621089897) (leaf 59930565173323))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 62129722662957)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 59930162339885) (leaf 69826572574827))) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 62129856897103))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 61030076637231)))) (.fork (.fork (leaf 69826438291535) (leaf 906244044492249402425136169006)) (.fork (leaf 4358511) (.fork (leaf 62129856913489) (leaf 70926084186193))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4334095))) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 65428794531939))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 64329148555347)) (.fork (leaf 64329148555315) (.fork (leaf 65428660183091) (leaf 67627683438675)))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 64329148440629) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 64328208916533)) (.fork (leaf 921101138278638931019851006004) (.fork (leaf 4227445) (leaf 4325749)))) (.fork (.fork (leaf 4391285) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 66528440279095) (leaf 66528440148023)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65428660084791) (leaf 926053502972486242928262037558)) (.fork (leaf 926053502972490749277473914934) (.fork (leaf 70927023808631) (leaf 4211063)))) (.fork (.fork (leaf 4325751) (leaf 4358519)) (.fork (leaf 4391287) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4358521))) (.fork (leaf 4391289) (.fork (leaf 137997233119323) (leaf 137997233119291))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137996964618299) (leaf 137996964552795)) (.fork (leaf 4268551) (.fork (leaf 70927023825007) (leaf 4235779)))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926621089889)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (leaf 950815326183454880137596502080) (leaf 4358529)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (leaf 4596271) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4424069) (leaf 4473221))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571525) (leaf 83022322917507)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 965653078595662189055595044870))) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 84122371432583))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117)))) (.fork (.fork (leaf 110511187435657) (leaf 88520954880137)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998)) (.fork (leaf 131405532487823) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4571535) (leaf 97316511015049)) (.fork (leaf 114908697059465) (.fork (leaf 97317584773263) (leaf 114909770817679))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 88] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 88] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 88520417992721) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 99516339658901) (leaf 99516071190661))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 134704470073493)))) (.fork (.fork (leaf 4522389) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)) (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 4456855)))) (.fork (.fork (leaf 4522391) (.fork (leaf 88520954929301) (leaf 88520954929289))) (.fork (leaf 119307817394327) (.fork (leaf 88520954929177) (leaf 84122774085657))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119307280506905) (leaf 88520954912905)) (.fork (leaf 119307817394325) (.fork (leaf 88520954912793) (leaf 101715631349897)))) (.fork (.fork (leaf 119309428072601) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 108, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 92] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 106115288539289) (.fork (leaf 4424089) (leaf 4473241)))) (.fork (.fork (leaf 120407194820635) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4489629) (leaf 88521357615255)))) (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 88521357598865)) (.fork (leaf 106113677910169) (.fork (leaf 88521223381137) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677861009) (leaf 1030033819615609698666218127392)) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4571553)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005875298439) (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015642808487) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 4571559)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 96218475782191)) (.fork (leaf 131404458745999) (.fork (leaf 131404458745903) (leaf 131403384741935)))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 102816619585587) (.fork (leaf 133602945163315) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 101717107974323) (.fork (leaf 4473267) (leaf 103915996995733))) (.fork (leaf 99517816152213) (.fork (leaf 134702322573461) (leaf 134702322327605))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 74] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (.fork (leaf 4424117) (leaf 4473269))))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 100617327796375)) (.fork (leaf 135801968418967) (.fork (leaf 135802505322647) (leaf 135801968320663)))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 136901614297241) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105016045559963) (leaf 138001260109979)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (leaf 103915996946589) (.fork (leaf 140200686117051) (leaf 106115691372719))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 95, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551866551)) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 141304358510783)))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020)) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 121510330736837))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424133) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 1124119076506712518494186946630) (leaf 114912858284231))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4456903)) (.fork (leaf 4587975) (.fork (leaf 128106595147913) (leaf 1129071441495734758279226654792)))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 136904835801289)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4587977)))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489675) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113813078204559) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 131405532684431) (leaf 1143928535577245169356555534414)))) (.fork (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558))) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 4587983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 132505178595529) (leaf 114912858284177)))) (.fork (.fork (leaf 132505178595473) (leaf 132505178579145)) (.fork (leaf 114912724066449) (.fork (leaf 132505178579089) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 120410953392339) (leaf 133605092925651)) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 119311441764563) (leaf 4522451)))) (.fork (.fork (leaf 4587987) (leaf 134704470204565)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)) (.fork (leaf 136905641107669) (.fork (leaf 4587989) (leaf 118211661586583)))) (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 4522455) (leaf 119311441764553))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 122610379350171) (leaf 121510733439131))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 121510733455565)))) (.fork (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (.fork (leaf 4587997) (leaf 140202699612367))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699514015)) (.fork (leaf 4563499) (.fork (leaf 129207986053219) (leaf 129208120270947)))) (.fork (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 131407277777123))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 1203352075904991068102371623014) (leaf 4456935))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 136904835915977))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 1208304440340565946931072008296)))) (.fork (.fork (leaf 1208304440598833875863278518376) (leaf 141303956250857)) (.fork (leaf 4424169) (.fork (leaf 4588009) (leaf 131407411962059))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 132507057627309)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 140203907735787) (leaf 132507192090831))) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058063))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773485263) (leaf 140203773485231)))) (.fork (.fork (leaf 131407411798191) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 141304358904047))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303419363565) (leaf 141303419363561)) (.fork (leaf 132507192074449) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489713) (leaf 4530727)) (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005152948451)))) (.fork (.fork (leaf 135805995344051) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 134706483601589) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 134705544077493) (.fork (leaf 1238016210652010589123188785268) (leaf 4588021)))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204444672231) (leaf 140204444672215)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310421687)))) (.fork (.fork (leaf 140204310192311) (leaf 141304358969591)) (.fork (leaf 136905775554793) (.fork (leaf 136905775456473) (leaf 136905775456441))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4497955))) (.fork (leaf 4588025) (.fork (leaf 140204578857147) (leaf 140204578857083))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))) (.fork (.fork (leaf 138004481663099) (leaf 4465183)) (.fork (leaf 141304358985919) (.fork (leaf 140204578889919) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 141304358969585)))) (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141303956250817) (.fork (leaf 1089541) (leaf 1105927)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1794139)))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2089087) (leaf 2105473)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84122370514961) (leaf 96216998600721)) (.fork (leaf 137998441078801) (.fork (leaf 98416558759961) (leaf 99516070404121)))) (.fork (.fork (leaf 137998977949721) (leaf 138000722780211)) (.fork (leaf 138000856997941) (.fork (leaf 138003004481621) (leaf 9663807499))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 13422362635) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16912449547))) (.fork (leaf 16912572540) (.fork (leaf 123154966773776) (leaf 131951059927056))))) :=
  ⟨⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 47 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138548129792016) (leaf 11677319187)) (.fork (leaf 12080021523) (.fork (leaf 16107044883) (leaf 16912449555)))) (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 12886237248) (.fork (leaf 13825064995) (leaf 16107044899))))) :=
  ⟨⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 0 22 0 (by decide))⟩,⟨(jointC h 8 0 25 0 (by decide)),⟨(jointC h 8 0 55 0 (by decide)),(jointC h 8 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107462768) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 105564391079976) (leaf 109962437656616)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 117659019165736) (leaf 123156577386536))) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776))))) :=
  ⟨⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 38 0 (by decide)),⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 47 0 (by decide))⟩⟩,⟨(jointC h 19 0 55 0 (by decide)),⟨(jointC h 19 0 59 0 (by decide)),(jointC h 19 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 123156980039726)) (.fork (leaf 131953073193006) (.fork (leaf 138550143057966) (leaf 100067638165556))))) :=
  ⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 47 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087703092) (leaf 113261777895476)) (.fork (leaf 131953475846196) (.fork (leaf 138550545711156) (leaf 113261912113206)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 131953610063926) (leaf 138550679928886))) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 123158187999296))))) :=
  ⟨⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 42 0 (by decide)),⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 13422362691) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 16912449603) (leaf 16913031292))))) (.fork (.fork (.fork (leaf 136352864600136) (leaf 138551887888456)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 123159127523406) (leaf 131955220676686)) (.fork (leaf 138552290541646) (.fork (leaf 131955623329876) (leaf 138552693194836)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 47 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 131956428636256) (.fork (leaf 138553498501216) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2236427) (.fork (leaf 2433035) (leaf 2629643))))) :=
  ⟨⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 47 0 55 0 (by decide)),⟨(jointC h 47 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629771) (leaf 2695307)) (.fork (leaf 2891787) (.fork (leaf 2891915) (leaf 3022859)))) (.fork (.fork (leaf 3022987) (.fork (leaf 3088395) (leaf 3530891))) (.fork (leaf 3580043) (.fork (leaf 3776651) (leaf 3793035))))) :=
  ⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),⟨(endpointC h 4 1 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 55 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩,⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 19932512272) (.fork (leaf 23690608656) (leaf 24764350480)))) (.fork (.fork (leaf 25301221392) (leaf 2236435)) (.fork (leaf 2433043) (.fork (leaf 2531347) (leaf 2629651))))) (.fork (.fork (.fork (leaf 2891795) (leaf 3022867)) (.fork (leaf 3088403) (.fork (leaf 2236451) (leaf 2433059)))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3088419)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 7 0 19 0 (by decide)),⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 8 0 7 0 (by decide))⟩,⟨(endpointC h 8 0 19 0 (by decide)),⟨(endpointC h 8 0 25 0 (by decide)),(endpointC h 8 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 47 0 (by decide)),(endpointC h 8 0 55 0 (by decide))⟩,⟨(endpointC h 8 0 59 0 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3350691) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 4071459) (leaf 4071587)))) (.fork (.fork (leaf 21543321640) (leaf 23690805288)) (.fork (leaf 24764547112) (.fork (leaf 25301418024) (leaf 18322145326))))) :=
  ⟨⟨⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 47 0 (by decide))⟩,⟨(endpointC h 19 0 55 0 (by decide)),⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543370798) (leaf 33354530862)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 30133354548)))) (.fork (.fork (leaf 33354580020) (.fork (leaf 33354596406) (leaf 18322292800))) (.fork (leaf 20335558720) (.fork (leaf 23691001920) (leaf 24764743744))))) :=
  ⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩,⟨(endpointC h 31 0 22 0 (by decide)),⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31609847872) (leaf 33354678336)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091)))) (.fork (.fork (leaf 2433219) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2891843))))) (.fork (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3743939)))) (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 19932971080) (leaf 21543583816)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 20335673422) (.fork (leaf 21543632974) (leaf 23691116622)))) (.fork (.fork (leaf 24764858446) (leaf 25301729358)) (.fork (leaf 30133567566) (.fork (leaf 33354793038) (leaf 18322456660))))) :=
  ⟨⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 22 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335738966) (leaf 30133633110)) (.fork (leaf 33354858582) (.fork (leaf 18322554976) (leaf 19933167712)))) (.fork (.fork (leaf 21543780448) (.fork (leaf 24765005920) (leaf 30133715040))) (.fork (leaf 18322686064) (.fork (leaf 19933298800) (leaf 21543911536))))) :=
  ⟨⟨⟨(endpointC h 42 0 22 0 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 47 0 7 0 (by decide)),(endpointC h 47 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 31 0 (by decide)),⟨(endpointC h 47 0 55 0 (by decide)),(endpointC h 47 0 31 1 (by decide))⟩⟩,⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080782448) (leaf 23691395184)) (.fork (leaf 27449491568) (.fork (leaf 28925886576) (leaf 29328539760)))) (.fork (.fork (leaf 29462757488) (leaf 30133846128)) (.fork (leaf 30670717040) (.fork (leaf 30939152496) (leaf 31476023408))))) :=
  ⟨⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩,⟨(endpointC h 55 0 11 1 (by decide)),⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 35 1 (by decide)),⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891942512) (leaf 18322784380)) (.fork (leaf 18859655292) (.fork (leaf 19933397116) (leaf 20201832572)))) (.fork (.fork (leaf 20336050300) (.fork (leaf 20738703484) (leaf 20872921212))) (.fork (leaf 21544009852) (.fork (leaf 22080880764) (leaf 22349316220))))) :=
  ⟨⟨⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩,⟨(endpointC h 61 0 11 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 22 0 (by decide)),⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩⟩,⟨(endpointC h 61 0 31 0 (by decide)),⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22483533948) (leaf 22886187132)) (.fork (leaf 23020404860) (.fork (leaf 23691493500) (leaf 24765235324)))) (.fork (.fork (leaf 25302106236) (leaf 26107412604)) (.fork (leaf 26912718972) (.fork (leaf 27449589884) (leaf 28925984892))))) :=
  ⟨⟨⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 41 0 (by decide))⟩,⟨(endpointC h 61 0 42 0 (by decide)),⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 1 1 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328638076) (leaf 29462855804)) (.fork (leaf 30133944444) (.fork (leaf 30670815356) (leaf 30939250812)))) (.fork (.fork (leaf 31073468540) (.fork (leaf 31476121724) (leaf 31610339452))) (.fork (leaf 33355169916) (.fork (leaf 33892040828) (leaf 34294694012))))) :=
  ⟨⟨⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩,⟨(endpointC h 61 0 31 1 (by decide)),⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 38 1 (by decide)),⟨(endpointC h 61 0 41 1 (by decide)),(endpointC h 61 0 42 1 (by decide))⟩⟩,⟨(endpointC h 61 0 55 1 (by decide)),⟨(endpointC h 61 0 59 1 (by decide)),(endpointC h 61 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 21441483431939)))) (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (leaf 42334217674757) (.fork (leaf 25839664226311) (leaf 43431850270727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 4342031) (leaf 18143082831881)) (.fork (leaf 79715733987337) (.fork (leaf 79716807745551) (leaf 79716807745545)))) (.fork (.fork (leaf 79720028971017) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))))) (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 53331750035473) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4276501)) (.fork (leaf 4325653) (.fork (leaf 47832447049751) (leaf 84114854322197)))) (.fork (.fork (leaf 693273020434023940974270644232) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 51129237069845) (leaf 52229017165851)))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078)))))) (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 53330676293663)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 70925010083873) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 55528894341157) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 4260135)))) (.fork (.fork (leaf 4358439) (leaf 22542605918217)) (.fork (leaf 31338833174537) (.fork (leaf 57727112241161) (leaf 57727112224777))))) (.fork (.fork (.fork (leaf 57728186064937) (leaf 57728185999369)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (leaf 66527500378153) (.fork (leaf 4227369) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4358443)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4292909) (.fork (leaf 34637770743847) (leaf 34637770711055)))) (.fork (.fork (leaf 61027123585063) (leaf 96211495673895)) (.fork (leaf 61026049777679) (.fork (leaf 96210421866511) (leaf 96214716899367))))) (.fork (.fork (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (.fork (leaf 4210991) (leaf 26941189365801)))))) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))))) (.fork (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4325683)))) (.fork (.fork (leaf 4358451) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)) (.fork (leaf 4243765) (.fork (leaf 34638307680295) (leaf 30239992635415)))) (.fork (.fork (leaf 65424633258023) (leaf 34638307581975)) (.fork (leaf 65425170161703) (.fork (leaf 100609542250535) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 35738356228151) (leaf 35737953558581)))) (.fork (.fork (leaf 31339772813353) (leaf 66524279136309)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 31339772715033)))))) (.fork (.fork (.fork (.fork (leaf 66524279136297) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119913)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 34638576115739))))) (.fork (.fork (.fork (leaf 34638576050203) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 35738221977645) (leaf 35738221912093)))) (.fork (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 69823350956091))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148527) (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326)))) (.fork (.fork (leaf 787387293610801321311109234718) (leaf 4358463)) (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 46734412128261) (leaf 802244386511814693860875452420)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 802244386511778662864833232900) (leaf 48933972287557)))) (.fork (.fork (leaf 51132995575877) (.fork (leaf 4243781) (leaf 4391237))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 807196751205625974773244248070) (.fork (leaf 44535523123271) (leaf 48934106505287)))) (.fork (.fork (leaf 52232641437767) (leaf 4260167)) (.fork (leaf 4342087) (.fork (leaf 40136939708425) (leaf 48933166964745))))) (.fork (.fork (.fork (leaf 48933166948361) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))))) (.fork (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043)))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4391243) (.fork (leaf 51132458688581) (leaf 59929625469003))))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))) (.fork (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117))) (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 61029271330887)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029271330831) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 69826438225999))))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 53331750412361)))) (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62128917192783) (.fork (leaf 53331750412305) (leaf 62127843434513)))))) (.fork (.fork (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 53331750395921)))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 53331750363153) (.fork (leaf 62127843385361) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)) (.fork (leaf 4391251) (.fork (leaf 64327672045637) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062539150880236142612) (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044))) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 53332555800661) (leaf 66528305946709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641470535) (leaf 65427317907539)) (.fork (leaf 65427317907527) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 53332690018391)) (.fork (leaf 53332287348821) (.fork (leaf 48934106603593) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 70926620958809)))))) (.fork (.fork (.fork (.fork (leaf 52233044189211) (leaf 51133398212635)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 50033349713947)))) (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 53332555767885) (.fork (leaf 53332555767837) (leaf 53332555702301))))) (.fork (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150))) (.fork (leaf 70927023611999) (.fork (leaf 4325727) (leaf 4342111)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391263) (leaf 70925010329693)) (.fork (leaf 53332690051105) (.fork (leaf 70925010329689) (leaf 53332690018337)))) (.fork (.fork (leaf 53332689952801) (leaf 70925010329633)) (.fork (leaf 70925010313305) (.fork (leaf 70925010313249) (leaf 53332287299617))))) (.fork (.fork (.fork (leaf 70925010280481) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4325729) (leaf 4342113)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801751228515) (.fork (leaf 876496006111077417330701516834) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 57731139264581) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4358501)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262))) (.fork (leaf 4358503) (.fork (leaf 62129454243881) (leaf 66527500754985))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731273269289) (leaf 62129454227497)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (.fork (leaf 70926621089897) (leaf 59930565173323))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 62129722662957)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 59930162339885) (leaf 69826572574827))) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 62129856897103)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 61030076637231)))) (.fork (.fork (leaf 69826438291535) (leaf 906244044492249402425136169006)) (.fork (leaf 4358511) (.fork (leaf 62129856913489) (leaf 70926084186193))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4334095))) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 65428794531939))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 64329148555347)) (.fork (leaf 64329148555315) (.fork (leaf 65428660183091) (leaf 67627683438675)))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 64329148440629) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 64328208916533)) (.fork (leaf 921101138278638931019851006004) (.fork (leaf 4227445) (leaf 4325749)))) (.fork (.fork (leaf 4391285) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 66528440279095) (leaf 66528440148023)))))) (.fork (.fork (.fork (.fork (leaf 65428660084791) (leaf 926053502972486242928262037558)) (.fork (leaf 926053502972490749277473914934) (.fork (leaf 70927023808631) (leaf 4211063)))) (.fork (.fork (leaf 4325751) (leaf 4358519)) (.fork (leaf 4391287) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4358521))) (.fork (leaf 4391289) (.fork (leaf 137997233119323) (leaf 137997233119291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137996964618299) (leaf 137996964552795)) (.fork (leaf 4268551) (.fork (leaf 70927023825007) (leaf 4235779)))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926621089889)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (leaf 950815326183454880137596502080) (leaf 4358529)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (leaf 4596271) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4424069) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4571525) (leaf 83022322917507)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 965653078595662189055595044870))) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 84122371432583)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117)))) (.fork (.fork (leaf 110511187435657) (leaf 88520954880137)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607)))))) (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998)) (.fork (leaf 131405532487823) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4571535) (leaf 97316511015049)) (.fork (leaf 114908697059465) (.fork (leaf 97317584773263) (leaf 114909770817679))))) (.fork (.fork (.fork (leaf 88520417992721) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 99516339658901) (leaf 99516071190661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 134704470073493)))) (.fork (.fork (leaf 4522389) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)) (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 4456855)))) (.fork (.fork (leaf 4522391) (.fork (leaf 88520954929301) (leaf 88520954929289))) (.fork (leaf 119307817394327) (.fork (leaf 88520954929177) (leaf 84122774085657)))))) (.fork (.fork (.fork (.fork (leaf 119307280506905) (leaf 88520954912905)) (.fork (leaf 119307817394325) (.fork (leaf 88520954912793) (leaf 101715631349897)))) (.fork (.fork (leaf 119309428072601) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))))) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 106115288539289) (.fork (leaf 4424089) (leaf 4473241)))) (.fork (.fork (leaf 120407194820635) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4489629) (leaf 88521357615255)))) (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 88521357598865)) (.fork (leaf 106113677910169) (.fork (leaf 88521223381137) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677861009) (leaf 1030033819615609698666218127392)) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4571553)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005875298439) (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902))))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 4571559)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 96218475782191)) (.fork (leaf 131404458745999) (.fork (leaf 131404458745903) (leaf 131403384741935)))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))))) (.fork (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 102816619585587) (.fork (leaf 133602945163315) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 101717107974323) (.fork (leaf 4473267) (leaf 103915996995733))) (.fork (leaf 99517816152213) (.fork (leaf 134702322573461) (leaf 134702322327605)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (.fork (leaf 4424117) (leaf 4473269))))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 100617327796375)) (.fork (leaf 135801968418967) (.fork (leaf 135802505322647) (leaf 135801968320663)))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 136901614297241) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 105016045559963) (leaf 138001260109979)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (leaf 103915996946589) (.fork (leaf 140200686117051) (leaf 106115691372719))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551866551)) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 141304358510783)))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020)) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 121510330736837))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 1124119076506712518494186946630) (leaf 114912858284231))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4456903)) (.fork (leaf 4587975) (.fork (leaf 128106595147913) (leaf 1129071441495734758279226654792)))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 136904835801289)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4587977)))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)))))) (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))))) (.fork (.fork (.fork (leaf 113813078204559) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 131405532684431) (leaf 1143928535577245169356555534414)))) (.fork (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558))) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 4587983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 132505178595529) (leaf 114912858284177)))) (.fork (.fork (leaf 132505178595473) (leaf 132505178579145)) (.fork (leaf 114912724066449) (.fork (leaf 132505178579089) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 120410953392339) (leaf 133605092925651)) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 119311441764563) (leaf 4522451)))) (.fork (.fork (leaf 4587987) (leaf 134704470204565)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)))))) (.fork (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)) (.fork (leaf 136905641107669) (.fork (leaf 4587989) (leaf 118211661586583)))) (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 4522455) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 122610379350171) (leaf 121510733439131)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 121510733455565)))) (.fork (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (.fork (leaf 4587997) (leaf 140202699612367))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699514015)) (.fork (leaf 4563499) (.fork (leaf 129207986053219) (leaf 129208120270947)))) (.fork (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 1203352075904991068102371623014) (leaf 4456935))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 136904835915977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 1208304440340565946931072008296)))) (.fork (.fork (leaf 1208304440598833875863278518376) (leaf 141303956250857)) (.fork (leaf 4424169) (.fork (leaf 4588009) (leaf 131407411962059))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 132507057627309)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 140203907735787) (leaf 132507192090831))) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058063)))))) (.fork (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773485263) (leaf 140203773485231)))) (.fork (.fork (leaf 131407411798191) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 141304358904047))))) (.fork (.fork (.fork (leaf 141303419363565) (leaf 141303419363561)) (.fork (leaf 132507192074449) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489713) (leaf 4530727)) (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005152948451)))) (.fork (.fork (leaf 135805995344051) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 134706483601589) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 134705544077493) (.fork (leaf 1238016210652010589123188785268) (leaf 4588021)))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204444672231) (leaf 140204444672215)))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310421687)))) (.fork (.fork (leaf 140204310192311) (leaf 141304358969591)) (.fork (leaf 136905775554793) (.fork (leaf 136905775456473) (leaf 136905775456441))))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4497955))) (.fork (leaf 4588025) (.fork (leaf 140204578857147) (leaf 140204578857083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))) (.fork (.fork (leaf 138004481663099) (leaf 4465183)) (.fork (leaf 141304358985919) (.fork (leaf 140204578889919) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 141304358969585)))) (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141303956250817) (.fork (leaf 1089541) (leaf 1105927)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1794139)))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2089087) (leaf 2105473)))))) (.fork (.fork (.fork (.fork (leaf 84122370514961) (leaf 96216998600721)) (.fork (leaf 137998441078801) (.fork (leaf 98416558759961) (leaf 99516070404121)))) (.fork (.fork (leaf 137998977949721) (leaf 138000722780211)) (.fork (leaf 138000856997941) (.fork (leaf 138003004481621) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 13422362635) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16912449547))) (.fork (leaf 16912572540) (.fork (leaf 123154966773776) (leaf 131951059927056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138548129792016) (leaf 11677319187)) (.fork (leaf 12080021523) (.fork (leaf 16107044883) (leaf 16912449555)))) (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 12886237248) (.fork (leaf 13825064995) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 105564391079976) (leaf 109962437656616)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 117659019165736) (leaf 123156577386536))) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776)))))) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 123156980039726)) (.fork (leaf 131953073193006) (.fork (leaf 138550143057966) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 113261777895476)) (.fork (leaf 131953475846196) (.fork (leaf 138550545711156) (leaf 113261912113206)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 131953610063926) (leaf 138550679928886))) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 123158187999296))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 13422362691) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 16912449603) (leaf 16913031292))))) (.fork (.fork (.fork (leaf 136352864600136) (leaf 138551887888456)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 123159127523406) (leaf 131955220676686)) (.fork (leaf 138552290541646) (.fork (leaf 131955623329876) (leaf 138552693194836)))))) (.fork (.fork (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 131956428636256) (.fork (leaf 138553498501216) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2236427) (.fork (leaf 2433035) (leaf 2629643))))) (.fork (.fork (.fork (leaf 2629771) (leaf 2695307)) (.fork (leaf 2891787) (.fork (leaf 2891915) (leaf 3022859)))) (.fork (.fork (leaf 3022987) (.fork (leaf 3088395) (leaf 3530891))) (.fork (leaf 3580043) (.fork (leaf 3776651) (leaf 3793035))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 19932512272) (.fork (leaf 23690608656) (leaf 24764350480)))) (.fork (.fork (leaf 25301221392) (leaf 2236435)) (.fork (leaf 2433043) (.fork (leaf 2531347) (leaf 2629651))))) (.fork (.fork (.fork (leaf 2891795) (leaf 3022867)) (.fork (leaf 3088403) (.fork (leaf 2236451) (leaf 2433059)))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3088419)))))) (.fork (.fork (.fork (.fork (leaf 3350691) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 4071459) (leaf 4071587)))) (.fork (.fork (leaf 21543321640) (leaf 23690805288)) (.fork (leaf 24764547112) (.fork (leaf 25301418024) (leaf 18322145326))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 33354530862)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 30133354548)))) (.fork (.fork (leaf 33354580020) (.fork (leaf 33354596406) (leaf 18322292800))) (.fork (leaf 20335558720) (.fork (leaf 23691001920) (leaf 24764743744)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31609847872) (leaf 33354678336)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091)))) (.fork (.fork (leaf 2433219) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2891843))))) (.fork (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3743939)))) (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 19932971080) (leaf 21543583816)))))) (.fork (.fork (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 20335673422) (.fork (leaf 21543632974) (leaf 23691116622)))) (.fork (.fork (leaf 24764858446) (leaf 25301729358)) (.fork (leaf 30133567566) (.fork (leaf 33354793038) (leaf 18322456660))))) (.fork (.fork (.fork (leaf 20335738966) (leaf 30133633110)) (.fork (leaf 33354858582) (.fork (leaf 18322554976) (leaf 19933167712)))) (.fork (.fork (leaf 21543780448) (.fork (leaf 24765005920) (leaf 30133715040))) (.fork (leaf 18322686064) (.fork (leaf 19933298800) (leaf 21543911536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22080782448) (leaf 23691395184)) (.fork (leaf 27449491568) (.fork (leaf 28925886576) (leaf 29328539760)))) (.fork (.fork (leaf 29462757488) (leaf 30133846128)) (.fork (leaf 30670717040) (.fork (leaf 30939152496) (leaf 31476023408))))) (.fork (.fork (.fork (leaf 33891942512) (leaf 18322784380)) (.fork (leaf 18859655292) (.fork (leaf 19933397116) (leaf 20201832572)))) (.fork (.fork (leaf 20336050300) (.fork (leaf 20738703484) (leaf 20872921212))) (.fork (leaf 21544009852) (.fork (leaf 22080880764) (leaf 22349316220)))))) (.fork (.fork (.fork (.fork (leaf 22483533948) (leaf 22886187132)) (.fork (leaf 23020404860) (.fork (leaf 23691493500) (leaf 24765235324)))) (.fork (.fork (leaf 25302106236) (leaf 26107412604)) (.fork (leaf 26912718972) (.fork (leaf 27449589884) (leaf 28925984892))))) (.fork (.fork (.fork (leaf 29328638076) (leaf 29462855804)) (.fork (leaf 30133944444) (.fork (leaf 30670815356) (leaf 30939250812)))) (.fork (.fork (leaf 31073468540) (.fork (leaf 31476121724) (leaf 31610339452))) (.fork (leaf 33355169916) (.fork (leaf 33892040828) (leaf 34294694012))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨bLLLLRL h sub fit,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨bRLLLRL h sub fit,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨bRRRLRL h sub fit,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,304684727966718078444015619,26611551472501694385986224773140489,2795589178279578608743152335584827031729545696354209435664,43567507215594198805125342282715154,42512821916204311943080085215842323,180786690887057399296261342489443831829,180786690887057399296261375476134842391,32886730854116157514563312765433374896712696565788,4496476306026850073976747790365,25151990491887668129870123727786015,22068687851214777970012097658523685,180781498580256658232740009300354928681,43567269502090665129625028923592747,196739373710084838569004015051107209261,244597423595527730689204753130610757679,180786691055414826934773596026428461104,180786691055414826935007800800579948594,180786691055417244786286724495748370484,3169205089899514502266808700981,140940972087,145237708856,3644650234838908657026756775995,36602664120129122504768,19473153499449085832813181545222210,3644650234838908665822849798211,271179793743935201530920368754601496644,24989711405599679413259709092335686,204715715884256666982823381618045620296,139865002060,304674986644596298298658893,29856826167367962444069992996016207,3644632100508856551023087980628,310731571538922934552498261,30506011840789780518678424959225944,3288099320137791868688260272218,3288099321908733349556975439963,3268289863133344097525284802652,304677643984648196863725662,233962301564917945434128989302559871071,310731127754063919785185377,2341300881777161219535163002824500014649442,329668097554835392535778668967513034853,2206991148294064896001969964121238533673771585601999573094,3169281252668872079474821173352,1677031139817766893050037790876274155720810,206045106109543777467506054760994902124,25962752021863400093065534578921583,212692057335377215059369014069516308593,196739374274607258476056057037340840050,36348613611995264012430942070116469,200727545010068634460472869235045372023,1644360053834124851057981014944967000494200,196739374185455023761037313553412001916,24016036828635119678110564402598014,265862232723678548598829126245079847040,196739374353883778023159022993400926340,1611688954707015909566456712245478370316421,3169205088866370713557492830343,26936109646286007343011323707789449,43162096766047774152942870219264138,271180036964453118732863071963556089995,24989711368122979023220606944546957,244597423605431251298635693903765213327,2341300877964058310528334680080217579884688,220668398865760987745790957904384790674,43242750948432238402841872903016596,180786690857339584946068513693184037013,1807715528375983369304425462182405211590808,285803329997958015855437189731939979420,271180037251692689122488069898568994974,271179793743935201531046476141237637279,1782706200384914396352170004643,3723878398533908730527130325164,265862476172014914599720371986606067885,297767842154862020708585894520412967089,1687921509249808476387323825459831031238834,2559092895774950292349103764194101960577205,244597423605431250413191978365706735799,265862395022569459364472591800288678072,40891873370475058345391996686602426,329669314667782341886507307093751009469,265862232723678548598829143839681810623,32454242362093741088905258800255170,14605048363887233698891799113863365,2911758290802637286683556647110,2341300877963929563555027474510490168103111,754363580306989335672810803021516055676202065160179915,3231290449596996174830299224357646458822958464067739672388808858143843077435560143,271179956122054274810828167504234025169,4912455596463784758257670164691,25962682735907564155164629111148757,297767761025218769955777781656116531418,2221506200552036980309000792616955120718043,754354809512866131716417206616317990087034840102605021,25962603507745050016945417319125217,289791500822561956476607493682885169378,2341300881777161219535163002771723456516323,149533593828,4991682551232965217129942749413,180786691055418456221277864314603311334,311059148824479106845913790120268009703,36348603640774365979220955191316713,34887794776707811614253449079099627,244597423605431251003163465779297947885,25962752089563983807211123655053551,22068687848796335998934887491473650,41657524977320113908159717963498964063937754140918,3961659608259324773984574607609,285803329997958016003047179914728378618,35374632025900666463176820036079868,487103097633259052834498305780437666576614059545738941324945625349,244591987919657472650655796081387278600,249914984625687903935524994637622907146,4912455596463820795857493037323,1644360048722908113336188652890461175058700,244597423605440923147914468705386664208,334986145461851585601670849906387718417,370210443416458358808805038768969879826,329669314529127012267078770800868200723,44542568424457712653901311507501333,196739374274643526250824648695112405272,957920064979232636976704988630423006101575012922626331,27099339509208760423651869536489757,1807715528375983369304425462184607456071969,38133366589275718217158620500136227,334986226591504507170974256626002563366,24016036850396227171037260188619050,4555904682500627811459051950380,2693952182760441666778899550511,180789044280418483373714350468254404915,3268289863133308068728265838900,40242687689799242288995239051301175,4912454387537965143628763894074,291121134486348403863161126539186868539,364893531433318695317189810527848501566,24502874186638529578146048844828993,291121621541477460303176515840265359684,3704068939758483449699226030405,35537218114064400044272287634624838,29856974723799453788243500499112263,1383005856507937219655295756560047774142849795557298509,2674044785497858175912212894030,24502874109260193320881697697501520,233962301564917944991317048545599983954,265862475864968302991017218532130722132,24502874146735860711267074377716053,1644360053834124834132871930343378427253078,3723869935167475475813290905947,244597423595537402833757533893366813020,1481023850745307100354381416260042962178397,1101580559825538042718301262144090851154053824177017184,904041075565377960457624274094220849208906528489476450,196739374353872897248060642359234531684,40242836263157024156072184019194215,26936099741556029352577140663914859,1481004570367263352856031381048371540398444,1481004574261802910617315697132754115498349,92084773446028141190846690888552808509841895985521,180786690877146625427060612515202601330,754350425007888804793213646610518458368510330698928502,1644360053834124834132871930343372253204855,1807715528375983369304425462182401990365561,134470283181828374355261384539073572209962262991226,32453915510862602248077773164024188,25962752096817538833002882751959423,42837340469862738669863241236418949,5268800961895575607762986799495,43486615319706200879726026239840649,364228917673139742095077090018683916686,366887373664709573840884704139244605839,45110475893359959425771834543509906,45434994447018386152554990564086163,138791063956,138793423253,41944676733798531495709248820711830,41944914447302065171209562179834263,139865526680,42269195287456958222492404841288089,145237447066,145240330651,145238757789,359576619450179031825574582286727123358,359576619687892536539913765307702710687,362235075441748863571382196407287812512,44218049870799285927118155486925217,140937695650,140938351011,140939399588,42593713841115384949275560861864357,142011306406,142012092839,142013141416,142013206953,42918232394773811676058716882440618,42918707850803954107855503203832235,143087669676,143086883245,143085048238,143084982703,143086817712,143087604145,43242988661935772078342186262139314,144158790067,144159576500,144160362933,147384471990,147385389495,147386044856,147385323963,367551987424888527062997424648409190844,44867086978116139380684467528077757,150606156222,150607008191,150605959616,150605369794,372868899408028190554612652889530569155,372868899645741695268951835910506156484,42188976845453308407842385458303429,42513000181990477314493308056506822,167492788613715547790515867301322297799,43163225779453746131677400647471560,43163245588912521484900635319144905,43811946032154885476094455557788106,44542112777886345611356556604084683,45515668438861625791706024665813452,167498630502384936122017563281205629389,43893095480028267547037878207058382,44542132587345121000604190248210895,44461220852975272587126889360789968,45435014256477161523720047385776593,44136959851301934857934275641283026,25963197756440607443559670334099923,40242836246231619887554211526119892,27422946894268903300566948704784853,32778869862939138612074338886488534,32941129142186498798633550201360855,2363088258262086410022882507213735972114904,26286993318058866233089087030530521,26936753373896771997326899487871450,37159692081219635016118158491750875,2537312830125606942006479476830556836663772,36672854840490146402280107889758685,24016036840724377838219262232367582,37159692081219339868212979138925023,26936753373896771997313700248064480,4555910727129671834804542804449,26936753373896771997326893313593826,32291636424574613711617968346075619,22392612138036380899976926449471972,22392612131991751801903780575941093,3169281252668908119266956415462,3169281252668872081673844429287,2733434475017242671953838477800,4437086614293784211702045217257,4437010451524426632295009489386,4437086614293820249297304687083,3723878398533908730527935631852,3723878398533872701730916667885,3723878398533908756916214698478,3723869935610413541557664485871,3723878398533908756920510714352,3644650234838872628229737812465,3624840776211147409582806471154,2674044787859293618926168248819,216680227991626147812073671582868935156,4516285764802221305012859179509,4516285765982939033117443494390,4516285765982939033116906623479,4912455596463784758257938600440,29856974740725743914825768683082233,3941811461496542637806823084538,3307908780684068547398021353979,3307889435804919377075756274172,3307908778618033211142551572989,3307908780684086572792720855550,3466384448673483194015612342783]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2110459151285991709536232841601432502659386632546980909390044590434476752505398592840561158974310755674043315624079444919648257872573662662691313422864425113704254258453908435683126594943162056376407890128708251894425976056850202790835694469052019662079118412205892518819240680461995004556962136994018868862311947073916953969831518440879806063569881438264122486622871861417274833109061687254290057317940259406598501602979526121484564423983593086390920967859886770048239505037877855983111619359223648394296399296605296376403364449848098996560428320238320504515498400409432526228247337989981920564822983024116495587462506878994954327623795693776407936963790481822876059567856035091268774730046929220766545983952270442315751493439474793218408425899635586807929517970397731656901539881048344554026571850766799214244286583229826277966857969401935045819172069976984894827655976361930698411256309140034959752754732743445953999566412473765204411338740904566954632160090183828182267994575882973363061794291112617395135878462833713930961256591188813186919607783391257869588367334730726598680833708500230830027182384312175497915424250479862412619399218456198437192213611997297706168814223866490381068024961297696355033570893252729115908130714662039513882129947684100442573523452262675133682966810803053285360494710531520303064075717596924150070167514383659790563154148584906439502384162400014557018507797341671973796327970199149102812721827801643314501310478717488021472749358635104769170396361827451364387306148329205438617730467488706051501977379718127139342667300692736680854000337802986743913085737905219621555289367404592719916869334151922668015149390410326622786985251608517447969252065336681362421614401323363977307997790741018499917073620787724964869424056312249838359612821798160026943207734570069896462473012871462956115085676899278644657527194176500053154627426574838913468254608204030850952294596312854521272689421774843849877664940597216667463897496029211534902381746629988444552548951318396692910345512210558585064327095860444263541619976789546318845018821955413605253926598145834600808869611676515664923920808374315449891355262341081247236258468786877466196677898811037316917436007793058838534483678915859877822749941733839985458763901040169698633367300683646684052776461217215029252490106362286227613032428245471134076188380843065618036745596388670694423377536627503448110709665263119388916631628679350435549747933735793155244795761450767677376355319417157826787386230072575407227996238881473986839948221206176373434510566355604545022668107573059490895001461352706447571025161543880640035782829212917135287382170209536734452662287482648273461061266430032066426557698725748926959150918899266043566778992256713539949663154002087326895916565950690920264626529135453578233585718945414698778493859475610649574287321163992546587827050033130783512585510114186332676230821330677957023379397854559127118843462649838186817478346593997604979100152365988697244663688364164658371805573573131514184590154233185738829225486674665798408429310288379241476975608299175887357957850827101611526625940077055687064403739213954597786339960558599920704513344239134506565366203674363174669883284247581925744127428226900995569127961628682025513529342116334591597770221691901080304473033546383563151903520690427008094870300985862274621232223719748780583120820543561217764045134397582560962534608561490533674998266360857105158081025198284945551913834749772658885607100498569574208819711045551110203168189239308781999237478986424165850748797158864412486971589472471341646358417704191143010125977230369809074596326902300850769459786614534608798449206872639081420748445262640062133733653522383471502031824868467197752664894547683208210708760862086001662220912974232168342120335154674353558965445101021897136700782881326472868187126480250349471944583502981232911099558932509075637129095897964564079312316452662832158151974307509975152184235639767783644557473715683201892201617522646478826333853281172541257158828505426128323983755396276025355660376292216685610843621791631316421799826991825591243040717703376772171964449444360146590299055430713106074752141768655377672305153194395485711230017226219249328235088694)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4991683760158784831759117455872,4991683760158820860556136419841,4952064842608042356492755145218,3723878398533908756920509665795,3248480404358026903089242706436,3248480404358026903088705835525,216680227991626146631373964474400739846,3149471794041146863020470637063,4714380351965818014969986159112,4991675297235325671585865273865,4991683760158820886948710453770,4991683760158820886944415486475,4991683760158820886948711502348,5051104882929962842485103202829,4516285765982812925730270482958,4516285765982939033117445460495,4575714142308998702820923478544,4516266421989107470946063880721,3288099321908733349558586053140,3288099321908679299764377227797,4555904681762703998716461060632,4555904683533645479585176228377,215350837716757361802056450171237143066,4575714142308998702820921643547,4575714142308998702819847901724,4912455596463820795851050586654,4912437462133768681051288769055,4120135278462438794664872514080,280485769175762097949789580204547707425,4833217762395335503453114077730,4833217761362263787724288037411,3684259480983130226464554357284,4437086614293820240499064181285,4437086614293820249297305211430,4437086614293820249295157203495,3803107770711970567280908046888,3169281252668908119269104423465,3644650234838908665829293298218,3644650234838908665829292249643,3307908780684086572791647113772,3307908780684086572792722690605,2674006099871630507778622296623,203386325559801370039341038806491042352,4555904683533591429792578015793,4555904683533645479586786841138,3248480404358026903089244672564,3248461060364195340917863092789,3248480403177309174984658391606,4496476307207549781085215986232,29856826167367962444069992995918395,3723878398533854687332139700796,28559851265248772635984480359682621,25962603507745050016945417319617086,36348613611995264012428742509990463,220665883688486002845391156710414389824,40242687689799242252902669551702593,196739374353883778023249103783383536194,26936159182022499016046890506031683,196739374353883778023104979797872480836,29856974723800339592255804840251973,36348613544294680262278551577203270,29856974723799454148540266781774407,29856974733472188871030606461702728,36348603640773775629365205426770505,40242836263157023597555461481075274,4437085405367964597072870511179,29856964829951874714095794441851468,40242836246231324739633639013782093,3307929330356966659838521578062,220668399459958907385740074008964403791,220665883688486002845391156707193164368,29858083935000943687647064321692241,28559851265248772581947881634042452,92084773527703884863265257419763031349792543216213,40891873363220765035519318435795542,40891863459698679883016460899717719,754350425007888804793213765458806858863089866888385112,16414829489969283978913743081716961672618578521,116933601584033242607104381085009596091044570010202,168823957093254055133703095283208956804547094123099,754360656589960142467069272452494732947959317037716061,4549711394572603867728902718383357571207631455,26611551472501989533895802172478048,35374939035030261663501614721929826,26936753373896771997313703469290084,354244615838900883189965544579389297254,3724019843887875384250965168743,36997412994932974555177245632369256,2896563935180329289225474785376220488995433,6147447124812327596330736606671781701749343907118799702654473120191089,27685996310166247366034910580650624420780673326820072931229854606467247489880150250102,265862394982955378107340423002442961527,1101589328612267463864897248809887679241786998291305082,244588336937369961579110928389862036092,196739374185475575647508677245140505214,372202987712335879953086845153663128191,34238985495089327314007140776120960,285803330275256584802972368094839116419,886073374391403111043590286459438851384822646024966793,47488005385650867809738783000436189590894863530493219662232857285398631056,36347989610424589072672802137445009,59303795131343256102683243438141650581883735514267013359347858575783465627,265862395022569459364706811967606887070,1481023850745307100354381416260042961982111,29856974723800339718400574065513121,30506011840787713996911619969028770,30506011840787714159041206554366627,37484418632984506334753980345160357,37321812696675042520708286523019943,36997244631460116396829827500610220,2983765290179405879533736452543422752723630,37321812696675042628810070742700720,372203474579307724337596985681841820338,5229208650011284809538661388979,244591987919657472651178308204752179892,1484762178059136712309388905867018780776934723655471799,163707363415856724000925370810305104239307542401722,212690516020761455292052988652118086331,351586728002396426389944414199244493501,269410657141727490356037909627606539940548848465842878,30694478267447386312201524220172294748310127874752,329669314667782341296265610299314705089,3961659608259324773984574411458,2989207810069971162606565849394205813510851,36348613619248818930129712503493320,904041075565377960457624274094222177554637016691675850,3054542024518791347591533774021105310110412,24016036964042337908667289122771662,2880193821469335973430541766318724724396751,60669169590530672656915390151788769981101738069746037532693204,7405904491031576252068858053320437284054703612198285415125,41378651200962698327495734434960086,3644650234838800511252675728091,26773880095735248403402004212552412,92084773446030799646838260720298616123962456675039,4575714142308998702786828014304,28559851380096725463352052007572193,233962301564917944105729211220783796965,233962301564917945138872997732151694055,40891873370475058129219219137237737,29856974723800044138110248872809194,26936109651121710621469840138179309,26611383109028836191610010159289072,8141604095638547892120304075643675190909192072249525736182,3644650234838314113696827478776,1611688953895224349403937855391484342440697,200727544564406592507241439458740343548,28559851265248772599960081387229950,24016036964035254214812402073211647,196739374185465904093413845215984358144,4728248030571272513877362856824835262816523010,26286993318060046824709804441834243,204715715834672574343773432228915319556,1916619174419807806578237947275339799302917,233962301257902770176704795057203450630,196739374185453814540087808143394018056,2918337352985941592883281858904180409832202,10544832519685995402349798394182754131959970044217669391116,348265037206907844846912664000298029838,8141586134879372922817173994998779313848241154857617167123,40891873370475058345394195710841620,196739374185453814540087812542514369302,174443973988401363246565036099699655027577094983116954663274222359,1119565070052276578189204072708470845502820126152135448,4516285765982921018718397141786,60668581112232381681842144953609831217031139583101666813416220,3288099320875715681430851162909,43486476661956663344217073532375838,24989711445502495691966087917867807,233962301564917944991317059540984763169,37159860451945310204367207345001252,27098388731365070240011506680107813,92084862659901958901055919439085961353863353996071,369546073282943220349425811689477051177,233962301564954213651331188558778077994,36997581374121130480728698708562731,372204042546194121397460360335843201837,233962301564937288689946671139265155886,25962752021863400093087530986476335,233962301564917945138891016524679582513,32453905642403350847595833979310898,372203474559489802933572223882201469748,196739373710076376088194644050213835573,265862476172013705378482625205320028982,36348613619248819002193903611188025,29856974723799896564089489206973243,1481023850745019875295676635358312045744956,180786690887019922300633359198328099646,36997412994933269703086823031706431,196739373710084838716505899046529110849,36348613619248819020208301852234562,36348613619248819020188510105637699,269408099156990343750078204944663368059641247310123845,5268825141150053860269454463814,7405832655303098032860191660972618321080153553078332101447,7405832655303098032860191661111268814701209764465127920456,4575714142308980684023291908938,41378651200962255605622576806564683,957917871656090382064249314435052859149450333234795340,1197370301700706506809311107352403561599478834421338957,265862395022568250143234750440870548303,957917871656090382064249314435052416427592565279462226,4991683760158820886940388954963,34887794776707664004217072038155092,37321971167507623768772758745551701,341258444614200906683808091031364788934652587824747351,24016036887872780005138174390309721,168821191800840131848027118312841203506587338117980,40891873370475058111207019651011422,303081509101040877041981006692003091297,27098388731364037204309177681875810,36348603708474949747400941826478947,29856826164950110498593756398719844,29856826164950110480508988338770790,16414829489969283978913743081716961676645405544,73926408748996567049215931322793485511502222029133313504482160,3248592836820578435619356939121,196739374353872897543190533140078793586,24502874186631445776217964878697331,24487590384080887751427735794836534752880497524,3724022261739514582722989003637,212690516020829156466243086382749717366,36348613544294680244259755021210487,233962301564917944548577176378059789176,233962301564946960096413500785340453753,6179746449874856632377844199900909518799882481691428524923,2901980534962489597410538748409165874566012,3723878398533350242383841366910,10544766676478624438165159962418319496776630366195948196735,25962752021863252519134941309997953,134470283546630348015702813886870229444198434116485,29856974723799896564157659196330887,40242836246231619437187652528804745,329669314608361220295993045049566204811,14274088619341188512830270403691151051837150097,36348613619257083251618719209001875,233962301257902770029004739477326795668,886073374391403111043590286479992213703827217709568917,24016036887872780095223363494253462,24016036850396079687169859078362009,36348613619248819020208303999816602,40891873363221060201438896298038171,180786690877146625427060645501893612444,180786690877146625427060665297129739165,218001099495982104173155836724024447902,70713415545545460784008519118240854196401973908633625456546723,27098388734991847698855393933857701,329669314529129430118501833881687593894,40891873363221060201438896029602727,4912455596463820727671933408170,24016036887874255834744861137048491,265862475864986437616253205729169937325,110356576607101801813674838146710059484302823166894,3248480404210543035688134415279,36348613611995263976402144514282417,297767842768939518887317081417414251442,3248480403915305045320213468084,40891873370475057840984440107078581,14274088619341189057571037272107088029225882554,14274088619341189057533560571699034524809991103,3308016377443467720003590493120,233962301564917945138872986736766784449,40242836263157024156074383580238786,116932263533857540553692416912386727294233739727815,4555904683533645479570141516744,414717572060605765074844908287144888883091689953543154379853272010,25962128096456822748526503732974539,341258444614200919313745958197302217302307576102360013,2896561276318610294322330200332875313779662,181245383063859461951829717348181540571412602196946,3049094187148236516265884678856758157972435,200732819238771281090624943554426344407,40891804034950016725963358953182168,40891804032532165086738498650346457,13070008007877329390585916222886971994437736606207309878235,3248480404358008888690196354013,200727545039799746109219751006428500959,36348613544294680208219958858781665,6179674604279636614940588084365065518103939430009209230307,4437086614293658086717048525798,1382957626953829077938032740529674411216290768360870890,265862476172014912385984982352971142124,20771683340099616241323940203467759,754338732058126180158546768177806225721440245445039093,1611692281590009235987237189431478521697270,59463377576053754148201198607106826290616425886526707694343161,6670139017639215296876311645028888114196259524670913516543]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1122774745778905578235808322397234110832530526152418812824108697842560037265735564239290725023825084125199382032550991798630437346716233115388276437991519834003231970391117057558210688576313554877859038864000051561657655775378226276605561314728185712957815958539374400156218917453016646932297905137206663104940813496240483767049860615552903042898137243047469842887280499209750735855326407373858900911420129782926912359981267762027856095286537671514676431001585820178690012072532211823310520083587919055450327059967131768391347262360204005472030044300067858972012761091713625281554005051109727663051501748832410848543505417059727502744877984506903753563785257604432648616988924232864368517425546375109625956150469689359097547309830787963615821918888574481899150246460228617183402844400956208974740319520148976646733856779799986398930091620680010665197022411271362794188328282330990482336264117386332222396412472907750859087196490422335175956627975585028714898073431585137011827936597538854678578351385445729502537266921827965977253896265689666849292072164396969328421898679826521190654839529198247447715872157158639038657067732861157088989131698923342146997085656506393784700775471492137876937817299516921190818539565118409347468173285370042027723018908142668652177445450672391336832186418607662341450888453306916628447361080052979607410408323584713292591185156416498265284752338873005404492767386636634220182300597385149032039538903860086032736676802213278978281943810986975776983752212041661898440557756278764752907345184736416344776388031437570438774728993449399975240030348648995123074262251213635528611884271588297193169969008179949200346584306292685759471180769088710856397982749159180890563738434094462276295468303530994515463849126755072935924914532090793954898058668603771230891197812938027573945032849103925363869264218938514346215826500762845986010926979765274146901935862660980161681805766283157715667842081777095402485374541050232103757644203171409638954196615173314882677742455617774656133202672085723738458386461552779483148929400903258509410952078134590308783667867704975645224139570798449239331072812261885469935130850166599991412295793612411967509490653676076754002883180357140835334490378028319674555230896167136616575639815908550520128308913441946733044412765079814083226831033119963545843337669343300421889778447941550020375147556003824701444355132448735491010614068222103342166544281252240667089654874833063108060640982691494981855024656678718920199225493986708557946968027833238782617990972207519670989179208939174194008252550975611357777624849817428654237080252315724569275796995138933595457451599125631237309453578000020930300401488836305524216420243928980043339348558323486978338610748830394716297782972354535308108720542776013603562258404500579873038745893204271190168878276315490764477381643474688637564346553942697831292563957413705307345626052069984926214219433521415442645449736737931120531654872928790094798291494896094156506699763292765623448998985945291330233227986069954564090141201398678569542476901374738093343602948266314513524352435592334399291223073109395142089418818221153576822412302379959398585049273235459300686652249729164862368835408183365506342585905547164364925140597970000337730580202981457664979524890026419582114020580686051695135896507856565862369127563179406780054111950199641553711110269408632011610626297018687665023650332951395337956453012766534587670214373427798987039125411346740980701452739801635407087471962139897848277260916669824010381091656604399087316952203438342585000218527900414356268211287766950474939720734160134165366946391221893928936949974530688231783154076268978640847824197637694093048925069557502106984952175747912772620647895010871485761122253446775165462858477539167414008389800412571523916821544151742811479548272078702703917542836741597364901046521340000395630465161850394077522948036806949471730009734795448945824858754902676601992028333849130739502092863840864616869295684043302436796602688553076658082642325020370522992964294995025394972295271048502840734259356911403406)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2814859607507293618933214021940750292456461,271182714529760371142857923549102609435,446096283949101959950210078,271182714529760371142984030935738749984,170161874014253134175289824463968474152,311059148814575586827084950650304992298,353583896776798888393265819896591225901,8438462950027488275032746026439729,13630809339457348391521168549581876,11683460271360928952060639893886007,9024219817992745001124991616551930683035602480209349612615,11240795298959860601965833106436535297798706285,7405832655303098032851550218666524904986008249998262932638,24487590375439851202489297511510603980506797308,573444381025842001777857164766312311646855747511468715405244542601008752305466287671137815332395088450817,52093929536524157818117,2989207809501746770173929643641646029346055,754360656991438892249641469608227899271229415108777224,2337505251030925999026462627083,116933333942393845466827308889964501684876515513612,86177518878,233962301257902770029004739477327877408,28559851247114885305742838762870051,28559851377683448706722867151115556,265862476172049973448723401007897777445,41378651200962698327495732555650343,18198763910524707482551385674676680745219265855,2874872263841643684921153998161450602141001,605597105364956284072161073424250341659959252163360008786559374777,1400916559340949263020880701721657102993421545244988920,25962752021863252501105148832290297,21156363474580986151871472836288440063636760774022523582938477132038674786218872824237326256502935333545412506143519873799677,40891873363221060147329729265702398,304678823567438418153084415]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 110751395512750891023949335303271474341927026212148082154148480481727013860021865308202235535136972153940870576117348016830449682248333376371926239532400470411097655959540527526615331065418518721897616083874437290799994436074995192296302243502608818122122858560040833163509030982067310048985679096143491380056208677873084580590269624431747695447017544638362638274791182428678320380857947383194511594837505679113327427870297469549223354565597789732559695946273558705212498176534473165896823309979196950523010125164173152802583418560955177286863641963506422819407281073862623173664700836404369489064529215335061005146935380724999385836323862560670882718071324606263255882736216060817668759429175825780098283200247726472976886986189101506764267407954560160118136543971905167827156981370641955290688272348122332963734108478857037686678376051854194813959699601274172484971855057544217686728041990736607420304261395764590557489461066477947396016405092706334554472431260173522006634786064708362787122596186577932243873383640256653572716999432116188386475326936892900940474500176804130568802985230698946296062763049011090594065396907150565531376676558904851856293717887660347890045368794785078210009304218233751471053879820358288281718470493133059823372210649541604897007172124951060924937014352709057308059757161663759734997227281845397779651457324845435287916520515259913038881524279087206757748988652319519000240903562365995563289599371071511395242574288397720043164483647483593766698186382573097380654553352154800816237093481213254988935219702864155539894870102029323886303381409955252271240178382267262598414625642828525114709784250085240855978857224299724116169291450171783288316512097314520938914546065582786269875191867225869464112794729155513066905602419242588919545773081671380769755998971151385310714523595771473044606833503248362673609954370098844699791124231485829474880026067545079586432673419920212428301029263113870042010323200161898202587574361061944660099022774949528818302529744552940684193595926322309771456589970597008225508243697089158773374341865042359606166396380328244181729230052771484894979422423401084246712884283258148424118345112542775905429263540849524002577454208127858954757145227244470124541416585251940592537740941505825007778334628415237127419547408343490170248388006310194805262247094837059750869122053347369700013563185944467584689309115014846863985199028696604073825838079564034359377287226972355659065732110505127466681610747477271169724351528378885865079738342565806584865372522505350966678539149549639396600474445472329545663478971003118380130856348742834854463619509547873834068258056722783721401591886325167233261204000850708929039385126960200169190526906768130331390757805134697964482130009785990516978401555026376215167227215760176028590806481754266843897191049834524783418124974164112203637297680815979112606160841871706090974488659925358318356814113401488074245628210044001264900475697235900)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [271182714559505990934475874395163989509,58420802997591841818116535014847968852836264531219058215616376540489684506,40891873370475057786875273343178268,354245183993966258135752028319805183519,70000534793193603732648579683387733355329070741146083423491765454224701209163365193888377193288013344,29856974723800044570495402229896737,218001829662727834747198721987784578594,236968727547448260767086522290024252662352056466834517009813837351,28559851264039846780347651235780137,7405832655303098032851550218666524904986062293192180733483,34888101785837554388561591849424428,233962301555014424824607943539160553006,289791500574969112473386983034631886384,289791500535351403996074101564446774834,59463377576053754148239326183505758960565624439221719981626937,180791640716103037802978328794078910011,26611551483382321910427464744834620,233962301564917944400877120798183134781,34238985495088146722386423364818494,36348603640774365979214356245157440,180786690877151461277913056608269047362,269408099157023010857464874322448136472502234062624324,3307889435804919377075757356614,285803329829580036330057194135986017864,36997502145959058812132676432303689,4437085413632196007489959269964,50358538697723125872576500857417077756471610240814985063809094849046386255,3054542024518791347592714365641822721414737,29856905399158139304706844298581587,271179793743946081863423007803809994324,41378651200962255659665772335011417,22124680549787531966599505094049096421189523036,36348613544293647100473241506715229,993845963730354090201080174089524756296421469681981022,40891873363221060201438898713957983,36997502145959059028320866741261922,40242687689799242252957645939316326,3169205089899388377286107469416,180786690857339584946068513695331817065,329669314667782341296247521126498342509,271180037132861326126063841157587932783,329668746621658110463587248389175547506,122151212659,1644360053833817841928238240636792017688180,3723877189608053087101741962872,196739780467530425495439910442933425786,372203474579310141894088338353777874556,134472423808343525672186717381100637300792832267901,196739374185465904240951760211743479423,92084059724167171417804341110174888804957871281793,3704068939758213198527815980681,271180037271499730046202059479529035402,196739780467606594905823523565910365837,196739373710084838716505899048676595343,16415090826825700055800632573809323406120720016,25962752021862366931282223063635602,196739374353872896067342901056752883349,353584464743682867896637870471059150486,168093117060717443690197038956795666505882535040663,3723878398533908730527935534745,27098388727737259745465289083917979,3644650234838872628229469378208,29856974723800044570455812294874785,196739374353871688765088992885726123683,289791500624483086086589599843102627493,311059148814575586531792921486783288999,1644360048722452538103547617197176958424745,22068856289649154070303106226591405,11280538133259982205462554617138135876362369242577743484591,4437085412451604391172205090480,40242836263157024156127160138372786,196739373878445893723133114597585917619,4152127990820226573958276153550868164364326363594021326639509989856949,25962742186043669632272908510729910,25962752089563983933305310782461623,297767842590622959166011719239675057848,25963197680277837977869680838186682,40891873370475058345392004472247996,1644360053834154618443012178489415758812862,40242836263157024156133766066607807,37321961263987309521768161523144385,37484418648699361344060452782937795,27586503679749123269300703365568196,289786957275600183955413381805773592262,350936555684355638941192705867319154376,329669314667782341296247591502758713035,26936099727048771907200412662765261,29856974740725743986942745207379662,196739374185455022285189681470086092496,3990348575811658160820210120964239717735922709887695020043773210105553,196739373710084838273784041277499872978,196739373710084839454447730584065382099,40242836263157023633650230003930836,180789044280397931634582743388680099542,372202663164052316589805480618274985688,40891804034951787901624815785350873,289791906767859638938543304787067803355,40242836246230733993472114470328028,196739373700171646552944082047056746205,35537247862103076625400500556863199,3723869935315211557992236619490,4555904683533627465186666747620,271182714549567412066571908728794912486,29856826167367962083766625080088296,36997412994933269685059215350306537,1377018815095212671564847581162046186099149934054971114,212690516010925636152086164764332398315,3307908780684068547398826661614,29856826167367962137818615895332593,351586159847331051444157930458828609266,92085531753035317749050304167553177492356555740917,353583896776796470836774495817057769209,212690515951494842859830994535776786170,6253336173601333798580968969486533119197025778808425125627,206045106079863439670147300489048037116,212686864563100137711684613937781184253,25962128092829455029901055595910912,233962301564917944991317048532981880578,220660610242190476886619678899851106055,4912455596463262281318677255944,22123733203014302838835930418744620411677742858,4328143050557626866833452570381,521084219304177479263852305,167502038204720104756529083238304880403,40891873370475058345429388673914644,25962752021862366931282220647487254,30506011840789780320504644432992023,233962301555033768375573541551139198744,904032306555553959089378864902300486450866221516101402,312388539099347892855931011531362998043,271180037271510610378578591138880165661,29857420400348812579478538015905566,40242836246230734011416126783133472,22068687851210498055109441380161313,269408099156919562359302658182893868680965111221950244,40891804034951787901631408023181093,40891873363218994166102640828258086,329669314608361220295884897078341965608,22124680549787531966617639276617321827729315625,40891873363218994166107038874834730,26449272401929003310474641363015467,36348603698803543262561294213355308,24016036908427175359814274518652717,196739374185475575499934724654927222575,30506011840789780518678416636679984,4912455596463820795849171539762,19983809010063978008470333803460376989959362362,40891873363221060489673670495344443,163707363415856724000925370810305104028201040451388,2700778631646068291820592621434194481289021,108163253709888076458093907592910092090391046592323,2700778631646068291820592459300206359779142,269412849394183482057630422354510742272736904391792456,289791906470754029510015972627910891337,36348613544294975410161736666748747,36348613619248819020206103096760140,4437086614293820249295156975438,289791500822568000662839593871653607249,92083792115220801366359102228858259138560774772562,271179956122074826697839982942993782614,13732644744760477662857886165045544297675492750495447062360,4991683760158820860555331114842,35537247862103076625371886678939483,196739373710075166867227124246249707357,196739374353869270913323647443304453982,180786691055417244786412825285314877279,92083792142456683973587307149743086726520095250273,291121621264178891503251301274023040866,1611688950812298089648883950951502147196771,73926997299119988028538974195310095055545195826336982946027367,40891863459700451058721893903013736,212690516020761456177622804980816680809,19536841308817737538718883716400621960361088874,890269192840706615316910423501282210260344936968121248753152563052,957917871879315610108922875606253559101967573994182509,29856974723800044570442618959861614,40891863459700008336870721944524656,233962301564917944991317063940371912562,40242687687381390667784777257949043,212690516020814649356425727430185981812,134472424053356800120242930429734680005809680684918,34888101768912445249696905691371383,2177923469780758495919401224712934495098746,25962603507745050016945417319389051,957909102869360940312429130533429382574964507863979902,1611688953327415915705866931619878406756223,3169243775968373949579543353219,196739374185475576975818374537202407301,119857585710319015125355296985217002404918193133446,271180036964461581656322212317681588103,1484762178014578799989583849769241347192864650082817929,329669233478722800228498581110063011723,40891873363221060651772470755104653,200236965076940294096053308242132148095163031230351,9024291662490232913640011498450905487912175721575389370261,2874765256281948936106044741713923188004758,16415090826825781324099216635502869290706048923,196739374353835420990374437826412976029,265862394982954168886372903193915430814,244588255807718247755431830149659924383,265865153450081387399248813215248291746,4912447133983083493446827644836,271182714549567412066698020513477564326,6794577987854740831413374264273098843541893816443281488652557768988585,1484762177746926299468461386948165046254923519136012202,265862475835275876673440246468148991916,271180036974392908297564157524103141293,33103021987555305858152680596969391,271179956003212031039557772898600753072,1197396607302843642783419493070795664877457201143748530,29856905399157844589160423312857011,196739374185475576975728293747220060085,30505942510100885079679265815664566,28559851227771334232054041977853879,134471353617613855778234573203020751582615065335738,354244615838900884223001227105633671099,24016680694065936687824075862841276,5620277838513471104152997434859958932336875453,371194017811463799679006100357000802269919720255887294,40891804032532165068693313815287743,35537218121317955232211248051066817,904041075565377960455108869058823410747661837083613123,28559851265248772599962280142051269,40891873363221060687869446086891462,25962128094038380849515685307488199,13247584645229733846751995899150709707252013009,297767842768886324823232579614715320274,180786691055414826935007816193742739411,36348613619248819020190705639200724,37484250253795317373506791852447701,37321971167507623768772767603922902,3049095516132774056459739129932759820212183,36997581374121425610610668426500056,26936109651121710621469832621758427,4516285765982884989921915049949,200732819238884918937041060379077351393,305742886036893412206410317690699126754,271182714549567408672370972777689913316,927990703253169466154378442547320940739615716728248295,6359095869060519912,4536115777825355249546074101737,54455112777958980425706,55635560283488315873259,27422946905149826026989548906584044,309730570083692253662900326761542588397,1426203646406363384273394833390,330041766449338994001025007,4179584210807202645549156243440,22392295219341694744553406400141297,21905774902143333542426947486849010,21905774882800077508576728058009587,23853123972658047252902510973786100,21905457970150020451226353882208245,203386325559850936588295129540283439094,36835133924361464179372770690439159,36835133924360283479665662222243832,26773830558788059699021958279698425,26773830558788354846927137632524282,26936753379942138965160792841164795,4912437462133696564074226685948,24016036908433078317917861574875133,3288105366537777359709937375230,3644641772357937108058887198719]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 9305037102542401502704407932202569986820602253769901430448043494311638340616424127530658788416007097294512217537881968620156911348261456343899877490057675545089218570760481568631756823737724442080710419572305983025099426557301930391070990610244499210944678893045651833687333680372064174673976706011741564952775381997624646107967780699217660471731134845241749903928040350717862470434601267198315083096849367756322629815856277559468473957136957397843696966097756643998783599747900878430929662971062233394442231839283430068264700717750006624856895871491492125945746313419603169330461629956160709262481087895011701990810531840105413328700614707186403096155969230628526436994124819760817524210145297387424586942412280465968264011591904389228402953041015015294554444592000105912057962286452176321886778273860551434003885063896775457245812536637930788844966403783739182684370757959569003278454376803109619443155833640289402090777697253380713794897329270084445395945881219305664860576455480953672605583985962661589751491921693918794075973894162302686663413581114296574320605769486995485712881280144546218979361527109003340409547096636980963029117479629632336171093165457485595087909993551412210440833859401387590975816581687310252386176532169278848849507159025924250899892698602533985957460992919442123756896399526954754407451730418389585519670722070667623871374400369270549413025048288836219485418861353931410742485079472251012836188312899004812110438208826633524041450499647156405639380952151759222709883517917033038740793838587662753307614286979357106628674278493562981411586438874023245094542626677635847413699702387679113307741601469163068200052565765971677497560966867759930338141239560689892063232276262642917046282985635636948099322749455548622561901893669821395116308489595158114005578249349453576940254204014109409534397837996726649297057728135079101701446371401428384338240747496190898713059619142395916553348595376999512688264039783183811573749195266261229919756091034422796625384427973272189803594124855709726864291265093343286634738113608040742067680496573211802460759303764158327494379595138943214866462497616579249756316303946516503357844703453824759266523771015768653935842716439374405440772304451063015745040226223916118587922403150857706630387172168178962267784470606903646174881054305194299644882683443506031322868146264459538041686101728396326714579498104686356638719132387405971203230636321952846787850999203299142167335446708345086586783691123964811169949367020758797085081621004495987249675172105661803019499815880875646775269085119993648797226150173788184762505664175470893203521835665200919233616877825593187763144579875374529036206800368251174722122439943035209239529964978719830330598091451942116182669940625290738160649148694828159856094552072925626300351119703540830404088929630841120020983088201194869716803770626822438021038928502244489254938757828894618692692332367843969008204481757894765346642288503139914715280328079945673517914288114908336928728356070741290347575360748564577412235010877421198720298527046153480352469719406821009627623797087317874961995110993119806602510212779267229486742107134941009840979424983642332088918197423718221207974073102631708067097461907081483152745603767781195387595216498610073661452041262823390725797473953528389182786250602666925795352632561448283539881446400575983201698608518964381116382729313260207961508598775968409645368521441765911071749324037141816844341348211734124662831636923256224923299029575956589696209967740505079246853117702639362255477026530140480877757121138946613553874069316102968540803601246922672962638042550402576481565911811745056720948389451020979749083128917731313953538722736330629746982024596207340024893240822338065736498060072017408265354936573744508515212619682295977835661158971431883032013831845746990564027529085570682657796925146247617384898947206159519888232516889106683400762690084510918459535726745410537493017147708995096780664576600609564940277)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [26936753379942138965160789619939329,3644650234838854561045811730435,4437086614293694133112160032772,3169281252668745956693143197701,24016036828635119642072964848130054,3644632100508784434046025897991,3644649025913052998207131883528,4991682551232749009157282830345,5268815476680301485040866629643,5387812481848380719962680137740,5437272044353652465894066198541,5546266388730122256313482352655,5427395123654208079483262867472,5348137943378281918468561475601,5556111869978225804651614345234,5149944211604387308210647144467,28559851265248772473837299709253655,22068687852418981315028874801879064,24502874092334789106400322591856665,28559851227771334232054041976772634,3248480405686318590380841637915,92085041136650255401567562208035560173265143863324,29856905399158139304706844298483741,28559851265248772509870494774728734,24016036908431602614427358900394016,2693952182761000181303219722273,29856974740725743968868964479965218,24016036828634381700241429459343396,28559851264042208053658877703493669,196739374353835420990320394630884530216,29856905399157844589160423312758825,196739374185475576975674250551691614250,4575714142308980675212971579436,20446610168748161147707222080231469,92084862730686008700551246006777682009431264335918,35374988619123491063346348387080240,2003795266946496588842850655980383863052337,2003795266946496588841817638312256127670322,41657524977319446616675792362226858838780171884597,754363580306989335007061059558211771195289048732014646,754354810092729078972239756392219911877909099294103607,116933333969643018812124374463653944861820362954810,110356576607101801813367781867384436560106065500220,904041075565377960457624274086967294291218753441437758,993848156205877428237179536917616913653569662451259455,1101589333251067505020140578154893813589636011853912128,41657524977319448158416254658033963592196535982146,32886730854124797821054468377034102546341315057731,32886730854128785505061630166314469766647735490628,32887310717063413337113088666322112093838343510085,116932263533857536659232071598319016421005533419590,181245383025747839290583665398798318501103398197320,904032306555553959089378864881746533872071292051986505,904032306555553959089378864863612351303845885512194122,1287202963437332084736957993318950218541094544068843595,1676260544721728074391595157167801099542558120644515919,9024291662490232913635358551379015227388464197112521824336,7405832655301804404521746210157450099587636540951109179474,506851561379422189203891132025252461470254683055766689086645049427,6647326245212231766,528337774221865254312089687,6791441433288087640,26773830569670458128924066040617051,26773830569670458164952863059581020,43162017529416284924488251405867101,3169281252668782003083959244896,4728297049178066305686955455784187424462182497,2003795266946437167717275608908047674513506,14274088616014873714212317979731992635019401315,993845969037969559076463646693601009167681156938831972,134472424723062409663727261887516329565473482250341,110355506171332270396523925940045996997198638979175,6669938471113953186728766882732761305357289013994477164648,883690587417443010141411715751191153053456997543196120488156960873,91604100537483805363338241080519284334023951082052334270224490,7131392996558560568125431551470896172697574337916505007342235691358315,40323965901572368797620515268139117,13247584645229734153762334567582469939475355768,233962301564937288689874613543615076473,350923899094260177253269396172833101946,981873342138933371906910622617085846730924689570502800,24989711405600417246976269611571347,26773880087272767395863820668868756,36348603708474949585266953704741015,233962301564937288689856594746522212505,47371851284030664317085,33103021952493062383989320865028255,200727544980378624075911516424575162530,29856905399157844589200000361732261,30506011840789337598651277476894887,297767842154864438412470994213272983721,43893184654028370315877685861259434,25962752021863399894898354881599659,196739374353835422318485967937972246700,271180036964461581656322210144965105840,1481023850745346749501718801246537436633266,25962752089563983933311912147687603,25962682735907564281265417603782836,212690515951490011878973037893922068662,330042799899376876561471672,36997412993723163165631924591139001,304680153228277177519577274,2700650360901086132196217806466628549220539,304680743416115494377625789,111665537269694703665118419022954895551,24130778464892081768527584213186219119128484032,244591987919657472651088220817162934465,304674839449082445487806663,212690516020814649356227553649929001162,212690516020814654078954333288272795851,271179956122054274810954279288916678862,579284300149192230399997247374061026691278769902821670689351047376,304680153228400322821888209,304684875630925183625599186,304681924332030569331693779,304681924223821032972490964,304684876135253575100405973,304684875630788844183754966,304684875630911989486065879,304680153120190786462685400,304681628967930617632528603,304681924043765008807893212,37159692092101738279995128829876445,304683990151172052455135454,304684726525533203746691295,304674839377007259263834336,304674839665255227601590497,304684285695328028318898403,304684285803414419375790308,36672854840489556052283616873847013,304678972456486086734387430,304683104599356929200232679,304683104815529711314016488,329668990010575771691486752166642063593,2700651025758581889497926816581279633774826,17841968310929617843360738850124920045288560875,17841968310929617843360740030878670349285202156,2177974650575431425949696433935590112106733,2700648366166636721701677546691299551615214,1807747429848149616841708500831930873714929,2177974647817043542611947248798174491842803,2482867651986213768310643004801319013062901,70713415545555692187499661325444753926600854592661455034915062,329669314638071781238229558939368167671,2700648366166636721700792102975761493137656,70000534793193603732648579683387665924196209214760867944138595280027240071568861515392206030147524857,2177974647817043542610914231103645591017722,2700651025758581889502649237168917458589947,167501876311915843854933376769248860412,2482867651337176664621304879841842878093565,20874869686511673500354990359444435985517385982,12132977521493746355425041868187851863735146751,92084773527703884619529689950133077192996951595266,372204285786550513659723744197178956035,20874869686511673500352570736917775651051018500,22123733203014302838835930271170667830054394117,2515536753296194613051696908370048096540934,2700651025515084024655039702085696747870473,307072114052502294407260610101258885386,329669314638071776663473119029069486347,11240909637821125807016848757347169403482315021,20339651805071793386457079898316813857680922895,303084430005719170462489519218013640977,2482867651337176660992755668875750781884690,2482867649227617889283267777316972621338899,2482867650606851458937300887297718837713172,2177945402042579981707936028535229224818966,329669314667792014030970073047151057175,180786691213895330036846605238414874905,24487590388068571738792155705548592903224170778,108158838135073633576611406277905128521599536961821,4437010450491282843585693620510,2989207811043229701046718158072346264869151,2989207810069763191098260230557455146686752,2700648366166577270352071547527696547715361,957909102869360972214468936833057843474824200190171426,180786691055417244639073092862415739171,4516285765540217175348414257445,80354307854042874266981993065891284620928771508292338894510374,36348603640773775629360802011060519,14809066945317745819376029289756504432197277993,2874769910608194964016022251136447634807082,196739374185455022727983607828269144364,36348603698803543262541502466758957,2874765256281929142365813836708087888943406,233962301564937288689856594747060558127,3169272794910591327533938546993,265862475865004574750264601492279761203,13462195179564098612079821026119834153533687295335450679604,957917871879315626062822910633974637382914666137917749,194387434737612861030036070161658319362414793201975,271179956122074826550266030353585805624,883743013771136959699151272264453783483364284415868284104408668473,960911027232569299284673786063610997258817632374724925,64284780483442625395964152784056235250158006090193306229414210,40242687687381390649757184340433220,2700650360901086132192528403547118459296070,2700651025515084024650464855450648599468360,4516285765835365080527230212426,29856974723798420806612965607774540,29856974723799896546138862640339277,107670341809546853618302233613796605289538512444531212737059161,353584464634741726735062828236680894812,2482867650606841548162397804208488406456670,244588336937369965121498335066463705439,329669233399483758415451884721966324064,29856905399157844462984860512328033,329669314529129426576726971729453685090,25962752021863252519119547878775140,271180036964486970131641859677476362597,354247699230681711719838945666519898470,285803329829580036327895253007712360808,21905774902142890748511584419682665,180786690877116401986188154424785017194,40891873370475057822970041866033515,40891873370475058345429388405021045,26611551483382469574447648922147190,2384862342304061599511407313988101670115703,40891873363218994112033057020746104,40242836263157024138059985339193721,670530016568306626094853636392462115407516064375675258,3379638221455840742924183420489578176364828286965340933988019213368908249261676923,2482867651986213768309608978326874747181436,204715715834702798374653448307358865789,196739373700178900403081743593564805502,517877265604706341283127649339514298069394501937502591,388070944092969498205854080,17841968310929617843360738850233032837511387523,2482867650606851451682711781003713915001222,329668990089807556408777752910582126985,2482867650606851451682711780999315868490122,117293223237707396938366115781846633363071630940558,12359349148265372008060918864127908967869342491816001706386,33103358707245695955364507380619667,40242766921588977184368063338158484,1481023850745019897055898432343699773168021,20447105414891166189249900288088471,6228294053515467982065545189454512257916267501945435182598693248735643,4745496986822182751436777271973451331967088532907301824935550373599647,20690444829461180379040253386299808,750438064028993073397543796081174043424105805133524836424424823204,28162522461257026085823043410266142028301657145712473356204439361285921192,2373964665282911193225364101751031268514218,167500578049527070769899166919892048299,20447006362761438534693826219874732,20447006377269433813784914374826413,20447006377269433921871305431718318,20447055886407638633657797456566703,20447006368806953184568901208775088,168814679983251466394476216417028603265093820881329,167500578049519816181963811017108920754,92003382771298332688586607788708741895354334881608640022059443,1370957236920567391484672589427423880770380828542114228,167501795112952788819752311604031920565,20447006377269286239832324698413494,1370957237054382751711597798307469018393708814160763319,167501876242591202540990276461815798200,40323926242752000407230225827371450,7563025313865621661329880052997294695966009062885736436877576062245314,16815703892950562350283254057313397214787246532,1481023850745009956058883831352976476477893,167500578049527067965994067716040202695,134469391516822406790737527496549814809278850570697,2373971310124390039708249346681830655826379,1611688954706926798435662228205162447018444,167501876123741705214676082296451635662,7562679754693947938893398866751071815260678893181393094812456727222738,167500578049527067374815446275374619091,10741033854918517768612084730862527613207647232101650667992,2221506862812799948659614123184756757928409,50624482917374825577117013332839787276895869747377621529139674,2700651025758581889502649543413692119783899,289791906470760073696248072816679328220,7258713083014374285680392011979001400620936962589162248671,40891873370475058327346811852462561,12132547385307178685761299984929150615064680931,1372169388653326091840809323926851637647845,170161630427217908075752695060433869287,2297891170954439507351533885930,13756446315764621479512003810186294446841452990174536276460,20447006377269285230990810910202349,227991739753979235498165667515899092595048745118509945759641992372665591405043,16414829489969284058152785928357830932761713141,20446451717255293780304226616089080,2989207810069971162607746441014923224816122,60630440154038951740570321726279170277537298277236111116337335533617027581,33103031856013376667031489992759806,304677791648736567675853311]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 5920277605659679223024615701450937349621161765152684914025183123132287657100233675725313554167209664836317993385708282197141166119123119349595918470483617143497232187951773932883339019252766302978071061775533419025880027953234755506934682957090865626123201164047446799636959758075345377020955787801290443253380084637396798871102463696108378638423897514157075799867728083475831686550121009061271684286419384258921541608929958530710115628014358367823664740427885256401659497329029386363246989039859496887651982954257267415792301768375017854736863966587799100289331122848357462565109602394549959320450508636883786573235165892748246695655806130650827651336191291033446701524438844915127568938877421302422537297236943386237450951698952199731463487016548685874846512610619465472064151458882528983477622532812775454048101290942791475485609182989613239258198133755235833130988184534505771041008885165141003051277221325308085676722611155946041938900655154924884106795207098534659914563084594753462923568507170136808691678652805130728999698446740644183268622044831508996663757103766955927280030384580584433308268691287847086634550449337926533106164244214901019907037164567480021714279349674968855887712972992569460432077230282628975939071573562392078498218152890532064554196648785045050213064849099773860654506202695548149108972564685557775960064360698663959965186328617216660756971175954299317739134241912443475594502655845711789693267010773890917296715176182172292947848461243958775521151402424789362037307409191317671312899130348444167986202974988037781360770034963753150367915450485201286880457088350935939727540793652734864161552862352120202430293393582108527530434911542896771816791224847884429843072016462192783344588720549092386842351980351356579673102409895535267913567323666598430826698740252111516641413137292290084236015603766570154753821482842473072107871354209309703890416468360901805230976670499953546082714514835169236505232656264430034320742914223667523853033269686531086625352426015526060953914182180359084861928179561110755202745139555859089653897142356694287632297178364269464113726495260255609359808264372761192808210574200144071872922414563609311700014021588067887167873620756120070181064135058040677953393357536084424018124053173902593455507890513549376042284523139716319501535776868470433938064108020850700036816561979419190155714590322208491386243088351559645727957784252001323440721205753432976008561132918337950574836879147854912461119968404070792039919386625559176634938977433996466563104408906864712779275386894598544299865617079938722008477246153078064561265747068018113984384730459449866243646939156819370323894501313276094594747422991946512359510499233831145269369995835901170929589127716625100244629249703303059189494374023060983187633468751496693853504072821919468270833279288160917222892794158267094214380282158902941976198488812274165747482976075959610072012577675266951710095838288562680830301576915048147824704064946043419225944926071812403384210748780437144314551137093910873691779444073559229644711254330419499367935972651397216943768188185590507932444722265716250602567114953374900698225489044483237615261985146002874347762828846015707848192485750329776822306331524194472707411337905227502503002989056015302047819092975116974799896124178902290617112104811645923855411886187668785971722728192060984373569814252832577096351978530104008185751136522452131631570028634167512031107371174390998669121802625819390372936679042336967004511367512703714077078158320223866427661153981059192781031073491452373056276186850371249927305345532018459436073728972448322318769351591892727446366600973530584065123878627127844867383063255627536632127349220367381172287845653020782585271494281268448317638336698093936317498018873399706127412325507353103264757888636459295138156844111544182366067175723337083969502079276919631491734200755601223671874661118444531217141587957160535451761355450536601339883972800898823312391884357192439029430211572135485580969147382294401885371994959537993782906568335408754561380776545476885830703000698902269985410550763467787158467580033609144197281996262142626323048598845377214273901794731593044659977341229019858374463966555383137566)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [307072114052502294405927399461793274369,36601943491407890389510,1611744787232410490595353775695535633897992,167497494845927632811634898681384442377,304684727318199735325858315,11182087272130463716535905196200673098435995232379865602572,40891873363218994148061854039775757,36348603708474949729382141777058320,2700650360901086132196218112711403210414609,40891804034950016671893775145671188,10544832519685995402361097481243455565282529632310850427413,163707363415897930312183618446185167345543248517654,2052698229119941693149811286293139039558167,163707363415856724000925370810302942298179268745752,43161977915334437496500294198073881,93547479541411055405915806910322756234109530806810,297767842154855974751142071091638737443,170161873905298689369787067662849415716,37970849813664483375029323817425446,24442988902323321888116868295502334363005491752,170161874014243461588573680669053295145,886073374391403111044969728024780001617800312910289450,886073374391403111043590276555918537101780446831974956,2482867650606851451682712087248488576195119,167501794994109331104427292192036756016,134470283181828375572295121454336536024563126409780,4437010451524426632295005329973,285803573664171828623017455461854550582,11181841827544776724524573536176541018321017810114690030135,7549680322524564829628023514660438585226997114362181543090767914932803,1643334372505383131357400027602518817533994791449532996,350923493178663382704348382329758358086,79370318388201825898934533815707905476471466688316403453025986463629879947525001091007695469163500038866996632141,13757044945738253948661451859797916678428998824723099294286,389021740119251909097355584422780756437910685589537949261110975566237967587920,24443005257149693727786387062892260652916546129,3437807917633423879621280656129613355633301604733772661740564803066452,303081509101033622749103407012896217693,903432625814642559686266007904993920350861245838223545510400891486,20446659706905161079362237061536355,5782635116757097062,914764081313339012424650088636048868481642,372204285954910357231648030507342895732,230707384002619201190799981999550573560276781856392459848018864029881969547895,1104537542790260334076830085721351796501005980577929849,117293223368391780953104951280611768917470023359119,15902702109234759246659865603708165381495896620547783047004193579061058192,1104537542790260334078777226758700331407064916662786712,40891873370475058345394195441425049,312389269266093624316066273632409295514,92082320124446999679465842095300925840064300751520,25962128094038233149460105430833825,267787759468780089926704595392187153733844916588298603648182811467861224168098,901824483449702507466987838526831272761764324258958886389042322085,1481004574261951502112378699079318522698406,7549502557413825754196012407359303937154911717409645678198562391235242,14274088619341189057571037271926930844622035628,304676168137035910117038768,914748130171741404987919293325068927605428,160191122384607943726809559158115474103,2482867650606851461354118644165521973844664,33184518033245308765127041485773498,10544455382109701100217297728778570459583813869058145786555,86380178547131259813042790748307542354878314260949255603755709,3246111838344346142313049422691045855772611419153586935815452848194339461010234046,92082364753189229353653675074707747687120988576448,271179956003210821818590253090073221825,33103031854804450847416890883316418,2248360270018290800717692246726,311724411601922060401037528116634720971,4437085405367838472087873821388,167497332071614554076065851949775329998,6179656643155398484848472508549089474741199126110711192271,7493747365420475328704604317580319835308530385,33103031852386599208192030580415187,92085264144102240707798977565218286656880203668181,1372152104875812453021110605523800820292311,957917871879315626064202500735195540386920510324480728,40891804031323239267055699486218970,169497016597655071893666098224668515036,91802515437929303231107641845037684513793230742212508108856030,36348613544294532688310568200706783,7258713081186426362198081911337670899005333752791047609056,11240697266397677963499835107559735097828088548,2515536753295996560780626887462794039794406,304683694895006758135667438,285804709538530755002259443099572312815,10544766676480586909198448101749058752931946201870741543664,605609961874627403396958097016796176343030214948303030054219160305,167497332031990796099714466293111102194,754338366459584160902660193446397482608184773153954566,27831103799026919749599872609009236585213060979177814049366756909475339016,92085308451555437099809052048697861419183291276042,17841968310929536713722324243443224256283417355,40891873363218994148061853771275020,134471353617613855210247835032715813140851075586829,1388519558588964785868986280188419819051791,10544832519685995402349798394182754131959969971649901959952,5392404042364013760587583887617931036706936521964152228000059598838548,6179746449874856632369868507377897115024809135097334078229,92083792115220801366359102230039012888864771414806,3397366348311638196746565385442003767113898478778617400284690191358746,233962301564917944400967194991364414248,107869958671444557070592212202732888936385672132788882623273769,128985236467065589264298308242542069642690476219181,422945295273042753701640852879919735679023292993066912061210073928,159521964027565905987051476491411921738,6179638673990403241250581795036620175992686870668878388053,517877265604929604403207160516232231312228462964611928,414712147909024709130428240961654541925646863688749274061042981736,64483440649071945139078559079648901158994668532673732382137202,119644556246516880505143408838857300871,40288427684706360859528,170161873429871681712716761385766886344,246086462620141285049309102757372130594896166236705142283498570815653693397977,4679301654365490824497531347645132449315199980184010572417223954456532236042820169275661335750375793942961147,106267434525642014964352499968788228892041915507246390946405375]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1002553767325616209924085757150972879178845711934519266942419463477348990923531659502291930746371872059120148807211963321026361660908176501649623250599563538140424376652500540826721976793654841125822078913427091372741387009147987433822263925295738797358453427468479480199570502132222363389122917508892712170737816306994937314035421829796980044991352072705103207135728614682177293011124703306814853095240136704024863544398398261114333221289557634837025819037336698975663494305719722026940370425631030612114095558746497252748953313479506924119707088842355729987329555604097792150518284570149485968545605839500943735369219711962311566791221673915801765120560239399503442372840335768760830869610240663873467276587758324257312757463894862487447138822524673337666143454679997814544472597514939167285405832765607343902140574096037742648285567260209132932371385779807797332249129020571294391404690451788600597080000712580896241988559575503821427853947376908548915248385522117119267961312311197799130783298355525912212676254671733721380258465831735414183912505210504007641136647248066920090706029392867997977148451194072636241534722592400966487861368218991431499477937012616662602182957386491346779362508013142444109521347692318064986994009493534091927957630735055063714215153153381894216243047736894209583090317721205979546836744223051894152847700893049820024063858123137615731387222348565374269962487633832625147055829337387997183266106391796233264511348000799623755191032411418064209257788695513979499894652250928935537297540607763669618556718729191880031322214152201267615603093368571330796518325284230907979681519923710322669501816162712283956681596268700738222428681985572113007611412437441042824807026458152245497208400608283644257364792565216925823436125225905132341652251182699193603693572123179991690322402699677483580108177235505509899613514853470534942458446025645684276567140475851470022301400949129385215746720438358263065958329088420646470992915187142759745852377203185096800304587721446260978690440274487057753722424718601696451597861164510399083657787337475544563667115654054850387571405271098340318578414332358404660109546034490477884642273778284821742572231712883662984146098140988258251299467191344158998161247659541747978942780138377220770966122106416044602844873441830494009052508468875090768130013945816379976887913065496367570507059923919063426077212096711306943076778538422002764616594050439620495086617933758518701041977522341691654012750142580755377080412676617954436921907029225134422491062923516923928613474826194105509335952614753213832145495108324836698761169840926514850308828384703392304437608749178767260067561959518003556500665048415853675759692914369191687768652013156175854652860473631869267533409465565884679572208524000820871205453362853416793545766820163564075734750687816340705489719800064599886132734537185439275703907141602774318932164917324021262628011552611435826650887572188568999400573257790414332287963650853935822839946191576953178867474041248251012615025653083195203557478082999078430565019159253454485342266902497893419369165909620275515171351447134892582657687731789743630624301173952085488148410855873272145385633802460583682556722222752526418857797208644227912299052685284203812479905185909376276581700939965482)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1922029798274556145704432085737845725174789,170161874014243461588573676257850891271,137396765127725884382987150896963015509404818545692,20447006362752287652493206621428801,1045463085700216556283519526053938842573928,7258713081186426362198081830188225443770085972603656477899,304677643065913888987978998,126832725484452003375451768097065128344015481189618669726120046160746804734862703682755833,9024147946090807727622075473780297745745379743803032247547,47488005385650867809735789114108979057361981967818958228046215061537299736,34060837988939222736892057769238656894882349682477028494463643037590230576853922782669,212690515951475500046591039888205815281,329669233508433362057115682413235019250,69727028226338190205306531211262976694024107464724381915459095322937677738466435108885774418636283379,267788533515896071471209932294930484730419300031581650980408795025360803700216,35534986499329909808073391273074150207637441763941681607935028237456379220923157087572869291940565283402531424131898052550143]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 52577776216916851501234221441718444056134032870590044934809729891713410470912843982747000409256277794883580550207555836055199882062216185348826535163069671235819232254201556522587400655711306320520800902397969797463421761694538566402984974312927690835822078241443242079352574285006681067786124842971258715723985125890138054785028556510982695358202085615519310866483570854307816589176098475036329333886087329300060832264691003331490480741402725759790057192353814563844646799848787937929412968369279731102317201022637303064326790512462801138213339002637912710629934611152374429308678873069510890415104587838314681016829507147848327595352248167720837769104547181658507728575879654007598833908115378876703958590838581004640411947789354451437375590442347977023119989786268944042141634618888811562358762092727465790635658913962427568844901900219398426556159826234224230830453446601698997222162979831493245413391214876560077637920565816539862764765597438185264317959877729741907168338011508630951301557053300968575511713272628137897513117129222002869886425355387276111058235387538537814684873067288013919533158321246929909806248372229965152330017436322559118716367867946551310041982445156641912297521427260774987674737522276667523167843702724509193024524059909403965823248646624074491616075675205232596841359641618742151150207104457056584856135846528936272450580291142774920720366360576965801578196489870655874189291387567494561316023247744487796647481255355257109226581041924453672424658681998158778565250106348950253826399727891511602955194834908321274005713159360075846582696569569579648529658409449656569095854179222964025157398695919807731012290837566178551192329791721406062311543181776414754680305628912376075640687483627275780241027712704796918855938008519579910427179452650483161732800972788161572511671575324767819438648451070799788000077721758647915186686806214978692569869743072823456235528781314846050815527454085436526999462283695179485668947917187776541986532211232859567231801181919282499584437788724782500584960393495994334824500275730487723579405956781103801090422967427799218258696267949965670540457603517290799029063150641957382047521773956087675320595532758182134412698209506649913355427275332231034458099145884137498035544447326840030526064208161334753597855994327258821554856085520444135159537855747467229991573935239441068232266572354035870148441326184208835963185536214763647465633931222905876211145298538680670523125883284406306571916327808934885486251908967342274702636793174142477805396610298267174555145089329380463158678696895803397413695609582411572240574099669323641858418223367542223502868497053359084896827403654101776417427612338390688428540984903818944705261007756800898188622716928130040185230698625280810051046435040213770821574343773677473777758853762890316538003614636587803950977928253290540006189237707054811447644)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [517877265604967721345782265585154984873327531009351200,22828553207318878925268904141739547962815432983867323135145873562643829782395616337500,110282303000786314635507731190307325748893379341881774679924398,6179596769816528234263992434676509319871788177848981888696,99756051176003617101115190237918798557882102324989,4549711394572603867728902718473438359848066814,2482867650606841548162397804182087240294143,15745268123421092439489539580388436235411103488,50361019029271348363825368823461526450054206677235828357562092954725261058,2795610132924768452861309493119417908160442721122765610755,19428882714675958714734536578096164640970695035782265336438454065830858322189855334158,15482510435113769943284219013093889015580752458395159806186914238195527377585598209807,1039013688625654723757087100993443093884243290372710756063216505597344382762948595054003986192,3437807915624947426858648543061005017265185532236102171747253544853269,419654286575310965192706120979126589021629092552183549826278399769,20690553774225576971531463709564698,1922051732889879957900707635496294996352796,20690553733120032708902090749386529,304677643065913888987979554,3654602098164775242585050554155,2528847396798548790634494169966706139904041500112592287867760181934058341861864244487900947244937047047827885118337279768149369135103]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 224859886369308225638656173600926066698386545390268963078672154121012909851633031676421127528079127881581085368913845662825275743173204011154658860903508564441322930390448823597104269299715785924397284227586264795355059192801420014119993170126180086478077171188474814147684853017518635784687239700601682493181005583439319909722665059630488661691636296414983002534916568905727870496778177352955165069181388907201171223622026937733467083916784998744076107241745924327479031013133029085523854369322672005192159243848171315267034133686250836996377864538578302531860186069809459593693811590703682297491295725802548640054716950798642016397420298581131361620375238188217596931075552955479643045969715388700334253805024299312109331852705314165776358671137163781408063728267888688923188578584581220217426646016438973760298101803742460602781279691776811502306229051548288401510786991876590786739853091736013257186597206797717477975191361230414152999648813929829263613066287329914955776616252060906434806827367761746136237505468040934533290705851629226839870648246173784850608697259009156189733592252652390335955262030761986231215990468009212915776293963070682848095527405842581108697568911364704126117276678148837846137167052296640257201931078956090303756790048743624756937916141523673026482353173475806590635986510505452196531390080063516187013089671927374432347913598504219981262345105256553038014086011989388127324013789537850852558579000366260696738328270873574724244963034140988522890355499429880769681256682131083844479474274308703150087972768822530762002621116743532305417222844090944623807658605700559211772609691491490747257784188111988558377791332594883188564114934523070302310003737288880395108261431838159185309815248603721142555148344504819428177998023966673074891297768435281623814501308531789142778477921455479995710202786245207011459353497486115324858543959641986246673229608359208535081962743260528093021416167862503579152093861843811246294937367116405147845892886527062540516510251885471169448066767758725789687936942357583397323587160318747544492236162837141679375896705936866344524322908403992419739108401188855627788922369476242280927626645855447906372370609477780519122796749971767122901941536617922594912408050538934762296170307704419742546931145673657672099357048550907152496249342590422019471348993467451019275096267670825142484880643941758520331640865382854535405783377454155288798941342240853940087600877852615754274076545215579973693019707849888179258629444623188840810592317515771872533672946867555826550469383014622195659195347907150304097777546019578715640548229632256893747076949958243970919823442998314883918519348065887946585866029351503653125817235419393681849957859099181571657308324085136837804779045295917185111818971933887584859356900719290368020568956728776173218870146577530031387743723008142087630179226901354226079740352944170921593766895434335979930015873113004)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [13247584645229734153758707199827817894684762288,754345308815494158587854797708381748400820957523222879,134831243016389200937350732060949994734094838243747,126832725662311367646128796507988658921416417281825043464748108593424499249933502434615786,1372138147575851963581154111155119449186796,167498306142263421845973518378131792365,3268295909090913988742438035950,111663590108855151976064366860700852719,3169281252668854067275066941936,329669314638071780352785843401309692401,329669233508433365746104147612304548338,250573514296867882464576573033829999091,329668990010568514447256340019353625076,1922029800222301323179875437059135282192885,24502874143112625009266541457875446,28559851265248772581945684219929079,29856974723800044570442618154557944,29856974723800044444341828588970489,81851808663123367443219438036189223072205208592890,196739374353835420842782479635662283259,34888131550802225155689387042218492,303084430005717961535859254456888992253,25962128094038233131441308874842622,92084728811869970424893821847490753507712086974975]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 174948347612477335589142752289166066985507802935331054749984576809056453818402589154807836113686417808392943417050106073573384342832265371139527333820505366203526168562388922357932132069255841967904204246872440605343520388069945271275103210668043129519187455398136003520444751738516889415215891267288468015971004070116273593413964638293954129780101993095128647315948401542960211140834040437499078780426204910367441388817464185857757478866098812597456211756813588919572446740202780596376921374234456978043537425050519595373260104468292919573019183759341923958438551227262507160727365150619436372530902303885277294527717254873948885705029578618992249769886989013580129634593616008065900524682034363869655741950308258655770346644329699167373006132235621938468091372048483471507323420329728279569654795682377692192706741050896409555659676378467760053961491188045241097637271575805686273615186314286680647430357762856903201995355016257943232369189339989206475344512359736870764898384594796944033130816065654842823109579007004114395278214752385794527086908641721102518901401750867024074022556638260670898208394929876661928580579561043552993724355954303996330904846022196320620882248844256846619898578212285114886678439748296413821559221078321943869355187966785495219491111427901534204387605201448690321064233571172578324315644927340216295537686365690971596021745929888086918807292854306373314761303014785471423583648469127265278182662516317114845026441249849237659625400362623742123431291976446535857540635532894326221665544651463587712237652471248544234293236487751377099654751497158518661218233812772240661093755399667278604752868438379136369321991641533637177794104340142620653528998965084152043421479827528831161688757057194731316212659775913663805287823405947090387779884534524512510560078478859642045952086897131932617894505071993388222981429937610945163291010962777715009360603059333947092409474749427932582813540115776239123147748083743356787080965056096988575440080739267604977833166122288693479116791179398393452447112936658184474088028237814467771773561129779789400969644708193908883899450096341379053362053860466227246405220971625975289326761030399421349326749785054752095845077088091492087044193774450633388948423455462364387645002456558664733174469850014858766584322362874648186344503432724447800551445305279573925708657138877183412271706384753161272874771669986023376864194343458966717036016890233182801864510926463270074649030650042020093989400515647052411963002933007038663411926584698120847001531328877680896434638105775011651991419551222118664059385984883102763282582471042248735871345437199013200422359645890342160111551887846213862175126832807841285417733580615347747839115335285209731609059967530403384191013710535879761495677695448030153382622965061158511955637553654884408525924004099819652338586182948485495787300575667935028472228976660232)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2983763293740570544604991095705219350536704,4991675296792387605841491698177,25962752089563983933305315077923330,2482867651986302903619214822414371353141764,265862475855098636584342330034737357318,11240517593316284140559790602712349349251686920,16414960158400128809844706424892042843464671753,167499036239723198503296689067814035979,11240523041160794598834677133143035605801017868,16414829489969284127477427242859373195942208014,169497016518490987613524263946319438351,92082320124460956816889737997452149853334266487312,754363580306989335006087464240839288349332417561371153,4549891071638355204385110300131858758770991634,70713415545555692187499663986091433922274797636704476765528596,419654286820486313430332111322678970355410197840164430358102516245,134472423808343525672186717381100619281996276277782,921570136403054901635255415353776506279674632604580816748855861784,3397351537967153289745712556312766400648303476009492848051575892386329,1101580559825538052688241634982946502166177450197295642,760289801454524900154485496759584015858919372796019569899527905820,1311161359242983126051279864466926465550610328681325085,110085996514856263118528788217893427366620039246553678589141534,6147282555874405013742248639821420624569288359469762682589175386874399,870505659072183443828168773739722188210615611216210198491006345760,86380178547131259813042790083531285185591164445654147453297185,27831022919186918395772176210436900930275901400501473536186714396471730722,3268293491239238730687069659686,4549891071638355204385111628441567045143863849,70713415545555692187499661326012780245000722898750492967445034,112499002684698207139300233358566396788258353947600656610173483,271180036964453118732862843232924770975,126832725662311367645751349025719545443972729014282376280255466722881035360640543630664366,4421878881276632050259178044066363143366997707615305108213900658352816,1053711998972518976410355629988896545453680922989044402,204715715834671364975213941032007901875,220665883638975654828929671084488696500,1676260544721728074391595157166590254937294052482654901,167499928180405556846685500115184263865,21294430418506025786934206514259845263562551551954648928953018,1372162077331204079098363712612887889191613,122050016572272969576960004283881919280771364233919,13143681514011552953858130199951982725437948920181880726210,43486536083079434594285398119260867,22068677948899109591681871361876676,341258444614200913996833975057638725687079334980985541,26936109643867417779956117622104775,20690553716193300346929986720899787,108158838135084935990274522282557622283185093190358,20446570511142031293219598322639576,4912454387537893033249575707353,1592496034794521374706001814838440425964910268768133850,121319088017330268441941222807873188454673724580573,2515536752160023149726143340483539511059166,22068044119972070678404813124018912,133742297399653932553023550355591360513519227708129,1372162074978206872122237439665054342193890,6277856098600407831335563757041282936593525055028922196713,222000466715786138177285465257007162094,50623771740655849536153069229643028357496828570649170274951920,128626952999588363535025632936630347485101756392178,1388519559319052276840088019777200806339317,51227329904197051601889869537933513690688031018968143828919042,271180037271510610378452472757127750405,22392612131991751801903781918122758,4516285765835347066117178303239,32291636445128713828308099138691849,291121621264178891503251272660145120010,2608766838508201674616624490330320515629938539731551940378856653691464363561558800,285804709201811064169026018145027433233,167501551605186830777913407659990983443,4745500262564993654542781149774827584229254864043647053783988840112919,1372185340687458679909501791967379961815834,5068884675326920163603731271065006097876821310525102633324542278345512,233962301564917944991317063940373488426,11374752229944840654428026110720823367454565163,20446451717255293780216265686164270,50624335767863306734774185807247300947433340549907778145362736,1370957237054382751711597699222698146071655949950919474,271180037271510610378578591142101394227,36347989618887069809970804823991093,92083212268622386088925522452896416045051169481526,43812114430688215932917387777712951,167500901736077409064681137526066946873,284382645289981826463637627415771429220217369099608890,36348603708474949819454132448699195,372204042496676520563914927684375880508,196739374175603487404589658599481156414,22068687872975442687037827812205377,28559851265248772635991076624147267,1677031139817756985902503183017230333518660,4040897443360881755720910545734,285804709479109633116561196507926569799,311059148824475478297567515156626940744,285804709201811064316636008327815832393,50358538681264464198297432556796091851189790528949461668920379696897991499,167499441600669652384740437931504214861,3288099321908715335158465962831,21905626349338176376777806958404432,22342886072011691961637246224417457918338413418542799486072159936268433829851427873626,3379507039685838438468707217497998063582964278226852689102290738264115395134595933,886073374391403111041561807801287367183800665108652895,40891873370475058129219214572823400,167501876242597248203610436286852506473,24016680694080989140907432874353515,829421885018176231448334187833915222296103708946266840945214104428,2786710348318873227418669344223313862347154354926179096727880766769726869754454904,976638078537204922323392557401766148851058654704086144763116109989882607997725969354622273915076490044285,134471353617613855778155325696807929695416668169087,1434238458082315328060386924145424450226966210208149225001268957831445527113845868446569571200,447606166437992490392351740450328299844841674001001433064397710211,546329209269126762632302446688593689638892361587204096438724305799,2373971976685538868198003291453093691433864,1508709613137665802145415503259554294069479680612377482,903462355051196744035353493254027433267285908622715830422534103951,8632008705818561102763300053484327952659468781320129061779,27748455833808976500777612638626709,3169243775968500065764688536471,5796875657428084449430638319593381232993879792916717618719965120308121,2608766836630899708342923866929583995637346894387911409245724759376355614055834530,720792869327590838045577312813203967496364960563408856070713287587,3248459852176353591022632313767,3169243775968500050368572728234,289512912096300745856400757673958811780130170109082638719802129963609187525555,2373975297808347677849115158994580443407285,770186931005577494672270534029560925255526182404987310667354219448,13462195183948603480510405288869733206942519471265655694266,222825580837325876970636417661116523513340046567045610651940363087010719411955577379365827,2221504870350406302625161279719902338655173,1611692281590177662325123501533747587851207,196739374353869270913323656240739656648,1382948127951373643553947296583581988535430464559850442,218001829811303610823643197290106332107,233962301564917945434092967101806715852,14274121287109781656043219307027852785155875790,233962301564917944548541147577282634703,28559851265248772581945682073789393,290370052970161854091564477485846026588871671232439251,48371752476893781948862551190357103847194673099394338277171131563957822420,35537247862102043067073891566592981,3248480404210452950499029427159,4991683760158820860556136326105,40891804034950016725963358684750810,4549891071639085450359005602841166739734111195,3050580465614672569824460448734,11476308454120877940328711399987507693998235183554081596384,40891873370475058327414990164370401,2537312830125606945633256935727222799344610,1017796326450663813898155357799849828476383095511163877,26936753373896624423361110571656167,26936753373896624423361109497652201,167499604147192101635728553459038299115,55445542294341141236571904406567852329117503447085393006142448,304678972456466284787672049,1484698602693371244583896582125369774865772768289793012,167499441897799447266140200160864019445,2020966483462854152982482050834299295750484877387216543411568552744592182723221171111421551615]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 490536932408515609121802603149723765822868616582776377100836275067385372229550240422973768151160134677979118528957976240167342185829238163360973717330934067132002920264127042583082365635035380289298948331093455146084650576317754729477177165935594345462482326999423380545646413076507427612382224833308821330683657860123598322146131584785814032701984870232455560758110383368690819089713293399132761348141747832257939405174872761788197717166209554934676420312258202422217461961450433756194130705815114470378505366684965788374291452155353989269972363856316207739627501876369757283203684791441029325294286718756187179003502781351894996906264654817099438083416940229014610142918996724977433419999167887102948685152475731562964779683145504318016045491879210668962909750485172295482257216472863396293971071561970810101927624245306884956258830123532408096465548930369456267822458965783655632179863837392011112376590591707399929277051947994095439986557971655465966217722654799143246404774287043671573862286848822727094208323916029634583999150536460418168021442040115137093279898767601714250575983360261053357473620395128153740355098512563699450966368878587062791389513622648214253099445034626452957029739648789271498119284686280665805293891596723587608771670438497384798324841391370835732657809864751682527116049821101861186669934568840540688788089222119821390653503566348958734192170999106424959239719551271574284022552825409630659508197370469417521372961556362655396138873704714388480800538048854644669065684036829027801150821016523421078893960755858717623606963372106077275927123208642146171511999448390112220786306061954247073181306414914695996814855569503291315584749164152474621021189936941782782483950136467076830281748394062251971291901986309673092756092425281734898836806431827650783571998722930759292591014907270329344920118072375202879151403867560310267013963097710127090130668665962648151664828009122515244273332885515496330195420334960600941928259372060759964776078814712330202968722356432795310579357474530468001113089122366600016060664665205086689978919646141877358601823266323818341379999880642438695584792534869501700879960033588113695393650193315528571208621384989151360041118412795349396170267241298150997068918795147176613395237855302228966882713162002346093819389909362902979599016410909448488736754781251527526840344081287399339408631155074422485244213212495976595687964326885842796138549711698434473665215232120092832116380089653036673869089899943066884674505290346575840654885806683884655345489466907661182249186216454853313255181367294057430548934520004613136824849245582542334545785156706897390230446161601975946063654935356902220777826039095601464140245320676207803902082799819166606951237840417979541499051538826378874939167230049715740151490982756430466633323635267800363806798653051604144361082319637016296136916025575269567669310765786896101617327669234805286207509665678804970003482184577038209107345183008295238902238700932144693257861457004362305886248602937095072048148259228830047386674038305055350038422138301872815152811008716881302454734072012820267535065162709415455887852415960502511154541239526436663292036461964291221266063984754314432686142723412651078373760349864432100349181169813367534120330720170898023807843096909034761871522011108044963851492566970998616987289634910747777568566389125308844867956636049940793011369907593622086807740357665410997037734223733097911258424595148602096394221347035652639816272884096300872150951203188764206126251553478488574928212771161708391751517815859362)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1043089252608904378815311479216177490944469709980325267066062018710424709316275955680793437231,51428270752457636129292060408501112944351180055652179135177782,421300394004132958095189820273153548831318087238102009799162504250,265862475864977976021049838185816269884,1372156757417117298083169204237485400925245,13045727517036719139706515356839355314662618089479218472059,20446719120773491859907853075096792,419654286820474321077174892942600403277532973470331614153742066905,167494411364963138232635986352388973787,1372167390997843182325326598617636428752097,244591987771101040273813874835413443810,754361387608398638003027989007692024501114316438643944,50623649057187056614599861399712563711039466072120820295312633,414710339833918894126371593756236013284175338244063364472428045577,2221530791512941834682012794204079522587916,754362116976473088528154916051268385427877008852296985,1592496034794521379358462059362475194491624354978276635,1916637791401333031565042201945319276553500,50623281258265652435688508088205956530871723748135438978917674,122500392956806846833014248543056580249770469302151884688113953894432648899422679583278158030425171246,308313276979778678637929775,70713317238357250793829702954727513024423799682114089562187066,169497016518490991154974862515525002556,291121378212013562399457456577247388989,169497016518490991154938736960138061118,1393964073295465615570123244738213183923519,6253336169945929161513681993632390717188142008210642052427,20447055838044407076484926832911693,25151990491888110851714699422803279,13471022277275381694905408898638493670328280400,64284780483442625395964168734792095535047210291313640053417301,526620921720361987243738208943877423678809810906836876363123107160,64284780483442625395964164085090436982893168134198359513900379,167502525230172452833714259541982979422,1388519559319052290140781153099302191932768,15482510456825118120819256472866155449703702272251266635773372405795140418322579957092,763346700432852679519204410774715043096878861053896043,2744204509781633191383804453363390179190126,181245383058420263670296488156393959781990374221171,167501632338591333717967703425415685494,1372146123917382318327371863961955444598137,40891873370475057822970041059812730,1372184007321346189809490050714519471433085,51428270752456538620325303120558441495624811058850756052690311,2744207168481043376139980616591798826575240,417973296122733561428490798124326078522433736650595630026361892033377635411338,20446580483577612223700399417369997,11240626494975706826056080641069650612033463697,233962301564937288689856594747059086738,3437807916227451113732749952948930948888374264404247006360301944481181,92082320124449658378925555332200090961659310646687,2341310183939242557876867318352200762369440,167499036239714737350724959970678810017,763346700789664608013255529996970494773883969422697900,1867720091756693138586907126601895842150769176136436756132697029998875272295753152,169497016122274003417164726731169736134,1372139477291110859945499496803646630274539,4227350230399250113785320862764536893424839744738577140765462872297082174621854358210458385835933637424104560748376962523191463439618842412165519434685597441522702850565631]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1540126877043670845499845643391531914923001692852833937624819830063692110105403314396045660103192761909012038533650969900425249672528970997001502139298072268289632800465833981140880802414597849383934097037589072949873794431939652796217840931488333022788083005172044002235432608334055472587957432334410990650021446885316144216000013402960557809135483598747422105674470724876169907181959170679385010146634910253619261394824504603714635251399945321661192132786488995366626322357414584773716025662923883720760090975517504662617140309756852611848214344771102103227081053738325063333888321224424602410087881048768044978249400315119473116088441678994167071217388733643473080245541170510489081862516806113855339454555238296000607762918021424702463339653732833451238014120315206404837371129319373569309540427054983434151930650363409789392722018333549336241779080537473812735228684534523105288323389431317225046857380272945088227594670122625666939984226643067068293236218252926495194035178764412685182569115652296776924134006480291393901467782099098527897217209463955556243874461519376624299072269446398057647375927613914524359794609453951912226422779293845465124678876114399256192149720792107479869980651402422251865800395291480780696752989140015865267963309221223015648743623256587002448740366552962936019619031706870821037308352938845498730221135936733626095453321658384689428926772506007130939324004795935329167412885734146954743205415003775976033604172028729888338447339819591302779413724727117272241713327152739124272143381713917979371012958933949687301973991524205518222673681685530408351665697610598454185653907193898523158482844945985766063100274557768952873029125383714220291797607731312062941917901030368442331983440092187595196458850546933366815947805595783024343969261154987827885755587421797822348742443209509461080274082896796464724670894642686375317701492081414240566920327956867067697355546336896867558414094515610665946855871279321781674251548782159979409909320983426433589817176789965871193286042068459218985432813008308118415325487111562961877795516656376271849787945831540668596349685996053434649827705114910826468738668615713077667149482738857261564301146448690622497341412012414759451192240165725312744630383913624144535241964512906408202649951474072146610800913579622853323022139575197185874383588374372036111974785306287904833021093091598139652994285441880837457624759164257990681695009548220486592858031457783105297820783619550948611927719700789729483572704949287906150446054535872908719124699997155812012514272187073492091659882088726798095479819349839498517446854756713775158740758718598755767885752567845094830015377149830195327717936902855533795525256307772805487083031413145486190413103227371997948368424899449688838609566633778397611769109621574067450702243233762891539596376233554561018817526432492699498486964233740413318032197541299212183971156090139072921917448348835904889169013703215833541819139068353610167885340)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4679301660928077450273363013997250745132729502783432272537312230162283233423804368780135343112346006320162368,212696925777303795548739181872589841987,69727028324128351364632889836985548089677116278251781331281230958077406021921698768236090709101356710,11374752229942812344118833290446304036479477419,51227329928158738953132195327185947687385966871245617230030518,170161874014253132404924876923110041273,167502281781742983899423580904552146623,6253336172871296674543928313976876148504464791046991128269,92082320124446999679307348292391037193886686783183,20447055881571786898325638629828307,829405008343602647165151821175019751153956924132077670633160320860,8511600137222699104134353336723857477723818816804401742431930570380579770884513367547630300800940,51227329904211302491722809517583359819087914363153821907298247,6253336155330020720265809115485646209831481538667463583690,1372152105687316785703973755092630518933457,1388519556073688476887064081755336770758612,754357000828462134723603168614871945797578386359560170,335788505516805344420849993344804000438134694912883361610039423637228024682954996535584443467686172620302521867573166796773107711]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 29295592480811173685354033505011962406658775287222663940694921771572244335666243934863853773092088565820441453662018038873445521500569094249331939391521622217210871488083368918976733802320996289850091749701855646432269032974635477913329203180593885194458563654964764360744193208261634215577271844134095823939694143177787873656672773813872398535132852159459641585083248179945495816084205392585474062951904323145751676143374322678217228748948168132621177918911189166755866776216446278310186508234186564308898286042436558976450718425554019009841636008530463717735812136718923147886076356088979394983520296334142262601828939879093152084773346783064671285204317537773866545930723609092021771845472281484879043919374154763688606180358559818939808161242588550856888241435385180034975351852051053519928015002051948524688007728065551696747901109713912463008391246429312821054769243305766063671973317593838534188502338497557932503530979934078186858258184282690717851834985310358007787767477673528036879608634765687150212242596908507723730159020106957807019427921020768827096675110128169637217071403634297991407900954139408806428573212478207330013026583253275250595136978751135971215298420025287679495473744688373385491968283323533477805579031209394642351192650179105309951003078265062646167032649026941243004225159372779369723150913170060406002340665899268284489238594235287972881945864703728126911309859136798763380677593197275003655998120792927873739304116850377329563317300934021285839009828704476868388131847239362861101011801870000768849663652216741648373311359815843643865141722387614426017872671293400988646605163966415038292407363835445852424890352721673338752963613021284236405894063397403312720445922675416169727390676033689890157860520108774075664806992474801002245511701701454563774401313777382061390107004411916108088227927113185568373893970129627187763646115946692091407400759810866260993233742976150757465078739656896811442178243849473097771412052517402992237744128681542765855570291416002368903749052021712528359969082344360362174317068610293238185629434176041853932924561043144608032681440029132366178695777579626239050993841502745367898947095243456356582533207769605104746820212696337999892560621232053120960581613309286005792018133788214618995141620461248235273301681779762300786415109929446464460657318637418623135441920727048436185271403057062620832784571915220664304013503775587202056402705435337856902999204762408495075514754250263639022454643566174063660323186087119879207416347157123219944307667003019956204918783289085598059643971237907120034171685062876849957446259878575671886270406978204054441600109795017740413731119236810559850526316436879581950939684900220038952961627014784258801515477010230372289337499910756922636879985764761335400452)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [181245383058420263670296488156393959570883872270600,50622790844718394950570734842890734880032532695036818227341587,1889954889749159926863443799435921189127119545622297555845534957423060887678331255,3437807915624849242369709355547499830793484214093318175949819803347384,1889954889749159926857819393642459702567226483858623615487700674826631332640172473,40891873370475058129214816527296954,233962301257905188471083896482554718651,51428270752457636486229207496099118223657926448997535704164811,126832725662311367645751349024514292805066279884245391225383381835964414848573891605015039]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 14789395518712303803465496626587391173074725416480982320062648477418158255438362389381602795611284375219842756373119528694352622601518054239926621920355498878365193523797395576627227096288955508597978285230605000495787456690158671986910327332262875581507037532394818908092366077355725457382672884224525256766776428586778263887806713461597085008759218757969362382225396250555783040467409096129255223895230365290988856209847130206636542844358580718328755750665488745670451114497831782305906040776520800658583165259163736982128693953604200813621585867563611722931040276482382496142994609845476032240855289177409967156624293987884809546170634994614507288771262315035249053363746294819608512252654981631940223433346048967644032801173086344723271304288536812103743752669179250458259810914050108823882393261748205221975701022252139636824220288621561790686841357170600695545458044204642537043630016935248273798292801484302726020973103725623589068591518470017935095093962205322415784170572908760811182205043029073823826608102832407594119006280738263887135031021046790699563059268832758517409740276622733068960322622166292493792333331591644623556186386609328862624707019998769914116979183436615167762097755384883567608239628261983692511037886432761383985861139756998893981196020545502889430321640825238161466196023081653821398955150598370074295826233483275761182170686223949000585674744162409436155249536626495330142177246947774959394127507430349017562590399268456344956552117440646879002991551149605284631649764003038768637275870547334471829764041118662936934426714793547378482594145840058931818125709142197827449120267909204949937593390168766069204827465032387817860398216134102662399984015484509328060410672045207592818824488226155109684638866558343070233148985309351090269661397120116046284461521847388238934151147163806088487487373359037953211464198342226271276321810718819349712158115410639690670080181225219914110760300333145823092775499686942799254422374974594540755795130269503470965349329446649096239564234560213522769237869879146275511048671101669105601183248886074643049023854801228154984471451612316579576920789531640391254167653092834107650224521999024616589837684377802572682174594825992637538222488696660995590147429780895478100548251893995911913164091751732874873615068595507008208774313182910483013673813521730315445374413930677305605401515441184987166177750144713376646533479041912772123224335203451950864642353100557631742903717202175596291178860955833808566495993189223948960131776441349913327804932573220859119301703844159574676597339105324034997385368820947931065597216019292079835743621904018774764768883691314996997122876840101770430675275071286795715820998176699950157226771798610886588002015093589154121029501012270230208437280242714309061246455164)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [707631244428500274566460667251401615874067994494151911069933644291,28162522429985407573321449702379795132014036392868727382998016591704107541,25963197756447100751516811624721033,116933601937927573930045495665076586558320974178956,414715764059134570761787371739984227281259724943544242371607538320,8367646111097945617620063500419018500967845448546780380252852880098867688628285896668574742471010552269712023,28162522461252807480958393121398384907353318987170208968980155065801222809,2003750069219148959219023051684461569026715,28162522461252807480958393121398384907353318987170208968980155065801222812,6179692550786806409130202671323238405348589807153174751909,6179728487288001642520804961323524309606729062416024349359,27831225117140814302407726334781855682787582891070524295811543589809728325,27831225117140813615834753500127805385476265725364407369541262599888743241,6794627350580881659917832015069910341182144188980050576549208865909702,69727028324117409767364423348245809927977228741497970685500086317422726781982806714323445539017960447]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 29126845203793693394607389562575111783747460918438954566506551816972498751718437205795879636232836324775478205185501307616472745359795200775142554807843249590139249776792990375795994649607523037023875948275173337535330718668859979591789632172537037657234514929420998409187221567766004699045995249622579262122786823426367184559447507044060959205874735735446969744073077129544314591565538922193593074567841405546924782392209841137824081728965765200472929326854532173147251202539788572351333359428820724622203015818089609589531634558944318377232963580784471303297924933380509984497716237908075284424004645942027130520757904631213115851587556524700093153514608155498007646282846607593497144049936073663583304695292642176291554476122624996124227339359819887174399303543596225462972662378646217717127956051963764149136032244029178481489553228337248198547931969279120052720566233025933567213847569629129227781009781226820418029315673171043760536155834084990570866429488581611704688657996079511009048673316533234286420526971268279903787664277260876269525434606877496565680671977825781023025433763970419488844343712007675753907308077475876204287861084596107312654531745996232258416796237442970514323507958567508067135564787647958402379296021178213794026569944194448310327946654951216956802329413234456406571649495233420467550709720487027600356598220762742934878114319111504995694256460448407648688745516530893743533113737065276881515571032025479794376476854381572303620789751727271901487371900890127081664866967212663286895423618888975540434723295552541987211343856468247477453999755602076645261470436578587801781111891824825582616417079832637658642100586492954643739833699813639505824049586473235478825066302086283112121973327063693632852297117711433329523810393989131813159746677597733508897127652614139992113452716129659605819591398175493938566961896239226294404588221444675394784002839838663496257415626016537346356086794709282481911558442816479584391716661029920205994853258853345945639772534704310698320131872106505332427648945273559188214402268182430347421005497049221022074831991839669464222882302435754140329189752444285740738505861504866830787292964339962130502901060796790481478254613890845096047262933449250936883668448397170724903540781484534479187055592856866250990018470534437413942290264956225969486763614756930793863157706249065561614049381687335150592166086398977419938758888911398490790045143933192158687184843370540406529649698699807084901418054861043516261462690223217472276105481489105921439504320527634700768373302310685262570445823891970452676816244165499044242175510320772849090771123098245157939392366642696682748346736280465170040387620511481174217107860845785313124528439507094555134074565895650652337792186029572681910433608673593726464107471811488261681060826801072695219387955356073979551597)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11240517577365548072279214576518151466126715913,14352189687573866260563837852431415235759355690241507711987769087364560596841753151948159432830205,167499036259545958709508904136156392773,15482510456825118120819256472719029883430719355776490960452132103466187487321629240701,1889954889749159926857819393642459702567226483859434931695816907161399836002069886,6179668615776231603998790348392924002397452008945113017733,2983765290179405972621319728826834220887430,20446332826654488590274411386383752,571203816031259461341901507535327892629732202590735584888987881616254264890123634646359451772197259029911,8367254154947812133810653698695557745525391780456814719110349116506935141247566134618772756563624350934216088,2592650814291963772801208917463963381323911241352260901062025547075649166924517566358349895065623089813001627219408301508,1047163324561588179612276324398275692021279218533614534423546307870730348243012765579655294432,1372130170991180280385326518306873105460715,187579995916264573541902478872851852120636512137248580880936844298978984850609790311092277023077027045523514263486384156307643161517798993407]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 16375279753508436943887328723498605248524620923259135659660847142754153579183353970059828939008435798582330687640000036174738598679511270317861576744117295523894979781103491757151648234563844441764525688629437710418727412994546042473929762509750437187863214169549765813645402206581834993324576368418056800809029375564738323705331954652232350726510201323243257857441675329529136568443364179622261068122337063506912696731761642193328771829072661142935731285167822764336686025927295548695154238777138811546831088134749201047019161849723384670906058336165927947351845288657243044242085521833480897118738344202645848000721916678479670761057212824708985190886507967825864060534082696125269462953148478036887677172798034263641446828697332198067923016696447926770079665639219264851444689127066534645399541118076621312229113894524577664587352552309136450666066807763367482797820269388979273163692980794483570369339891070442185471303668092743912941929169707382930535388155946583643867116950937500359723127675774637399910724010898273993203193395091989422332836620533918432625545332251783539528903982145734148267403227951151221522079308500638454191787216451837229461190028799619700566174399741284746945530188802035089070133870146255977063489667996397968477624782205346247144355282411560999338648198731588200326177398405726370095888851347730897913822431294542310235474716385690534458333579892353516507036041813919947194261899108361893798054135661996340544451335933019105497851074932875977849654222475206112736057615359931465984607122689818875597669592151578092064804549263654218719946101856061206632411481364614690088061868647535734272332244826240505288035950515731245660568503198426962411605245828845475295914723493025792371531625922203416447474407484197124386949085709788506707725578611918581728166378771552824600501923892998801376479761289970182927943500313341120391711488546876230703544486482314131371821801444062317996021396429228009331018739532668147397602920304711715997116940836252968987741809367464912259551514484830803295289918857837009212607189527931785267721382094048093511469778580061730110719380719529143050823419505178692509302838929441995402420820535574859451540721283583692022803608634220465676955449527464239927212371685978375790466488955580466745847460824942910661954023440114315213458368556464855163169669468294970695037074940928779553720896494893289361074349215381625966413623858848555890530499747101518249938530035741189355173396036073504712716009751016814047052335367119650868189213954377111519869777011254748180969587155736640659845485249430112722343861037547323855326966305330782301550126982009517128774423354800366537975480865772936911113727073422974118608526284649852069626673680613941642905989712240750720705639015816579684500961003571052892834498845)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1867720092640332375232004856329987079934865363536128405351834996860735088617074316,8578361954808530367383767649470621807267809546003794268186685770413957234540271574910163910504228,69727028324117409767364423348245809913165879846747538980661119727440762859238043716831894485342465859,1039013688625654723753995051218694516276985683969282700525064428060959695391416790799584702320,167498305587648146373233352948524789619,167499523294823238952699866193611599737,414705920067712230599345273436138553495091759265309167262242189206,571203816031194266741031496736881514357206570456334060222947678475732859608990475862313088378181412564919,1252389994361261591570544992900283451420602,11374752223960150270791098694127133301158457282,43162166088271974506668072732372931,763346700433065029008848761653777226863627982334373845,1043089252608845088742493446972547095973626708503372208220747474739515644383705222293368188918,46600736699306499603281088973833338091413955724419769497175100115943868536496259463445164740931049840645675003903]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2140179464665025641537186963903539267535431239624708580454824489891599861605435789106408455982200602870618160221683938626845356156632593316968111566643398670863328788254618766546369047110400991561766483215388747320217561190776739275995224851882834846847772506903800920459645015959024574219331424916481942485487421854482640464927482419679947039591640852484984874263883119139016203812807600222859688392813206363340782186116283863472725149793300501559382220567475882773049794786895723307621745955314397064305544799477069604450710547144421845993482289374810989420501435929849233952216554874993714196282014244554404274117406522178780961952450866735208160003181997665490158082917573951877171243502035415993601399829696320735594411937797652102991867440213713852524909931833275662649670888799776279675036237766079475627689505055979059642050305356964448554599119771446221107204730920120291639492180613919708098987774891913907052866482947841197790001762735173062642803239913029595319793878021837457866243430604671866213798444599816931250353528467271201641074430417236500870621933945514826025797775597538224281316419831074274845842941828257991812174209550861791373669715996027766804598283761399343087785505265427788860754779242252297356986603204965238941088834942871359936344614380344449894435918147748813981599466206973050881530028891895699449589021467085909747902398345192859473568771755233585403325749721429155958355046099741091582233775899854220935563501784295770679288309667514068741166059009402519142571921102119900714607697288253331857279234286145901390918339559812680767088980828054518870907191794947139541024342761808844002101803074226706037647681621269440105824350583585891895833405986418064837421995678395765783812205017095109687019506436397496233771350638646634216582833749223967008068740737125619972037725199409647558404849218026972911863792304487337852391014013069190787885443487972975351655377792487826774008976136723953395558555272263927284308508816884165415168355831759402673400450675545572462770139102871109797955484092478578168589957597014659809351581101892648418395501479017826409533057213145429719865556545652496725494461818954064530023973970073338156945310412699080463014658106041740856433657455258381860282644271630017277150589567411861957006557825668376537144370942303947808474866704964731277146567478019860699500097622285996518700796621191187460085286600157727836557533400526896482342541157840407776479388410101949770337218770047993472894645904037058658974305964797534048353325643214087835305345686117029563359716714839093697332897059041271889029827080362382366469704200482588719001116121547803850900107295308999404637539956949179943403100193050242590442567227696295266254187197486439064681678811097878723623078309748668040255944620)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [329669233399483758267769845741233025034,28162522461255619818847935643418437191218434910056313503087464524627947555,167497494845934892860166913716710060097,230707384002606037556002288790883837443238831133307908244134676506369144762439,1388519559319052288930379233637820714627144,221991055301402318554586568375545573449,1644411896403872430714625743544165386629194,495763044569721209241212906624613170697688612207591841568087083735370554945699,1364970926213945665628677721864191739839850061580611749,1889954889749443011244582499994627916292700168334472746080773539444783336252354959,20690553774220558592344529016598929,1889954889528371448569327306777168552710959218796680070009632711836769147526099363,8511600137221363496992727459502662341911346967809106472581088850212770370962575395227256934740409,1039013688625654723753995051208821087002387953737950226069329307062814226238088105938951188937,4679301660927510058345093392590556609532271579073781703741028303807866503150682292267079751403969641728553454,492562959006941157237429568693544368383870948199492848588599368320991569782427597771858621814535513295654406609547775]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 78524403827985682011551067515133941155430983899238598864392636161634243277585938845745532272082994840896822121449905283531192788211574655536438697746355034791704744632677698722161960284076963202433117146094946917802344097355162450931656258206221231593146838668688607216276486545876925787011085078138199391806603612750983450855465840210453315262299660110049652504139331964958102269298718694049423066460931902537757592604617198752022014925327345230942529281467195749242082215535655126753461465923469907874261541675414925717461839149706951556960801418100069563754777795197396090341839978737508957728063784952727217162047580775141393866395391369757192401282698688867884188320474686499191736363054756420911958260262557945739780395276466761150675568493412167570593667417852829233070028165825255786632203478994475558746234153492597739683871002887637118575989653774420368550877238171559705032358199892362279169599381229506854664818685963687863299875965357792389010609286140044367096480156087947594935983970330374073327692850419095878596967141665994745781451048145667507746442251916354376006078966075401596848122736853003304634814825258511099418560211516087671715746167468571227869022999383436631756317005055037052997003060196213990876988203881834784294380458445402047197364422663287024986808874623199176950313023405708334830529991916139746608318104681422339486884574621056193587958433256626251261646060219763774549120829101335715084860946864179564237423338947737591499148707188639324873192025695422484416415084817477193498968319873281891304259867905413879668561918049510178478053015019241103239072278951329351720700293301713613568751384582505098938041039734153080416429960001543011226113181658132154192254734003776208047170980918938810568004985316449106775807891441715071534846740781310811706879602945390774879103428534241253459394642724540217533584244639310609313296754263831435990062778278627781003810058474079907470511692124767428991996699412596971564007052307420400931065537915569719553181634866998477866544288216420750005480425442417574324621584508181875550548785609539941544874017057694612971552885150422807323637843839550384748590161767050263095714677456295192340547543187938528648644309810179570789799787234401902349937172309797834656150915759567366392017922594392952950113564012995320440573505505876639518516844859564638869285317725312458116533914161687599751774722195173253159516330300284124381287246805757679667544811249100596136293560130379135677379467423509048164814711935937849445882147149825177357392363264510605341084582263797765040557763246616448173709257406694440431284659597585920708576673386192972524580899264281222762032633155044806751104929253048193623892690593077217890169687076655937325763866047541336182668837676768788975063146169212)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1889954889749159926857819393642459703191685461709137397042287748477449117659935423,6253336172868531028206432149558234202687380066762042421958,1889954889749159926857819393642459703191685461709137337593358798040628375366775503,15482510456825118120819256472719029888546287302321254205607528552528614956547679826691,2177974647817043542610914231103645592040196,32453915510861569230414072198476550,126832725662323128111785825466705512378527156795294408654399601589706748248482507317687291,27831022884626098083445562450190405416774857669901022233315801788101800959]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 17963834066653208684423640891756183623076839503972969135877195015123079625877069886106324713542511018559957636089021561501873886068732803036936601326831035000361781376209018202357937107081474455086475900546770289545257707692963423751889166997325659230725766689868489655881383223033564876742051828925211411921529131232177039723723093236030621195298574179209042093384209102590249123032568511873327068456781177013795046761678911543159445156668978916167129846740058310030986895147474833408226298833266300317418371351448813773879758113805547750508687316268995328342367349844272132904297595707188245023745379851991723902228550167296672077140456579822708627059597149867436590395678974050642355943826294943762948204331712134901850591274754192192101175647484952642292848538410368160889690729765263054030138127757440968500160984463564871201947502566272074758551955099803101512960800212129809937808464975924541042633555117614103500318010924122506510636829667808107456484638352245122239976371913842443320767016326824597984215508491824041245288539140632801428173174229181616934273901418190247379362096389712118252669984907026055772875892579892990877971249709256001928644080732303006545230901149952998819038910184721494682266375889902790506167061800221287320391502732849101041740453468525851137265491939671599737033988307110273111822842041660488658758086151774388399528418149330167861446273701639751766015762103311418430097810857897796560502211173820710659445995417046465142071997264296099104552208337733678922872037115263375141015293756048939764774172467704853136148644575104423470352798474882854551008070622269022017001397365380077173324349569062943705782329199176041104947759845410159168838861953145433680880374469745144269485497919269229555129583154053674043899579414750073764256368833840179762925736294841756138637219696577517068021972972371819023725363812665360808466985293312774228651842950267596226211345928723148449358984173065110516578573609088214119493556078909248466096645592504776335789164320499055352678164064531769199452218368861349205957414605189846114852062116703880804603075974975084013490669195536602013173208571059444189749784621623022958970328882321164941251931112137927104845258389361058511507071247831657192977974410682280343044537350588073441678383017683245531640204483575987777474764815940366697758408156290359867269411696625260385007570838547736266704406741477142351149390099081556156832369340248419855148771207375350142297276182466696953337100798361337146335625055817773696682706101230626352889513469250844835080201080233888558084258634540520786117577893353636799259721319693408396723717177004526344322144718988451636344464737982716812253388341779365016974509981316969220475351174183452784449914799868)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1388519559724928290988993433960505783563311,1889954889749335171457913897435449248232352089811778197503083377154858921811358998,16822560256563904723413290896486533865019659187924576524463772968505916329401465055275510527702310,93181970267712784099274641711162927279034238023057,754366137087333760491317411976137758072655928923796893,1889954889749159926863242932180388815342753028263324553308562657551643779793008127]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 12385072221386782947087185947940231910110933134782380408840370426299481275125636697058260481847207161040349455574439778470795052364506524798594455391805603053327423205961660477904572911115597358483276251780792521463503842460730928924762845878957030432511291068355027013299153577045440594464424944375448932920472042994253931353595253249820839222663974525616742742972795271233265111650491324323773155491765624351259210666771661730061937103641496427332629606674418650664873290522798493953011426368680462870213392955676936122561553109313185938260930260059850278092967669942629551352961324456494972514198809227136523098946641615781068150511540412648343588229702071233404521662908188148376171217672561635109707612945268032798004540985783194933463330329904805459489207309924267190917044968804711246485245151665647501221542032357446315831827876008145376124434779543867412426452377698655826980285159695905893595883690665350365294002831491797586727279428450221227209638644430648406196496430018007587341287492051867754384999718648737745886727227760699167446856620197792910261920490816755971477127738610238085479630837318548018767123432464682870216507993443150997204501224771693379040396906422194869123124918331188592242140077642049532848695204700765813603522789495908853569653813429132822749497292965856665607684105243451833780204047576376331936658132527056448534245711879827188890172361832736809702535207698804835958331845199136963033873612860828466182695149170190471381429763271793749473032138936847741714870312577230434164278500845907348471238305310297894276731669838667026581434859804220065929379369605034395053509861782327386441624876180353587645676711543416165913981488512248160018298702970873146355331279044810084862050969408130995212771947024012582979779483494235801990464334315713059166849545332932398348736237536838741984274862941042721754323698523361222039360606923592483580919019808133685313017408798548266232644476434946336931689527902424417776457838076677886470216969363796690452013867946077779606439954568130596155889459028226631114895039603235318993944582317740103335958781751771233504588328080496215838331634240311714972022473619443739624133429025408543622522340652029889855352658830953548227349258747507252920685374764930290707038435516008312350451422099928533351164334265795077594336264323910632101021362889282136975369039397749194192386447518240648270232653178123076128469703598766212744663956169398758363762152608723540479336433236986312871900855082751728019117812971987618412995465050249749363032945264862356596807239852009639677843674334185759326953000424341410805488631197001942515712040822217099809977151129541881171787738356425332011069156985193863171293170395408610077684411504481803148697162016452254636)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [230707384002582998884011156450495569237266291712541178905438964088288988739076,20690553774229857318795085969503749,126832725662331269743060370336828492249903363864289736159218008732732201588404310723639061,1221319930682120948971051443436382126986079821590443805,127330231031362207939353912699699517450024624135842730720442276376730463584024257724790682,1039013688625699190635771542015185271822559460358619791930754356195000765149062700668861659041,126832725662331269743060380215480241970601102729615143319050899682965895116690563302274982,1039013688625817761735150621245240808647844336227499710559849633522974792355275659770362705919]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 18027426522140081521440047736664921882398399687322528209984254257760557936655632246212059732622849576499639141483602258411607849251112931391343699055679597501819207290476262549697731350779412344127042797803924677167857296473444144146543239933141686757664121451573720092343559665253600382458304435337528434727593885301796297046728776370171301345107249477836915628692659119136098774976741956518136033957181801583181307117425501702418206827627223078411126317544311611729466986046948047281196268983713463560002134054659505161514560146706534171769646825326586785752433678621579453053427824585483755548590350890430896906434392491981727578415092730781053990696429097903304781229553603431343206399677167655078725867929392868537871797359692829386886280190203267413979322435111920055648697597082520487291593708150286020602205179148730806424414681380300185268944056314681396697499456400211184957143683152914699033502016242452494841307669605435730726443596428979820949255619247737488076427425573963131567624882039031234932539166425363414431733732945595848950809116622823113627256143537926469534237825387028224720268058854428682626335681178046211315688865334733693847411722864094432823095458993054347471485800977066123102735354058252908252727085742183483122381224067276544609561644833447534003070411011869794156529772116640032487246466212844646818767679489848266737223589553720643417892993614354053841185160737859724778810524677631799638279342755104027057334782735509173641975393743462790833797948147479900256619164343199514569634506606118271425417405952880198657584475780520325130171414761126685261874527223733570039776385454628013557801051359495237580674683505955265601718478498847825467946150168566223656238034191441609622051010536530917037379679330880967998244510558270656643353365569273945941499548739730086858821427931760344169124357518645099531213099757294972233131567336219372466151553916481418662385200299159601522879562330947102989889199946057651985281142204545456619816818058283895349371023772296397984705220858362260435881366758278568446796916645234687485179924344353683630233098594502627486451706785975755307454226149041689159530425388345713683508819545234747667824719321806242226981588001338728792827152261348516874590996091818859550684617143270282138535832001069379878231473033393360476304271387459304041154400463185379829126955631245354849331881371312026011897848269477286454997487887828865246431885784517206469965890608002074904327574213258301270486729604893723637302043036261228196281655269765711609024218898347008065041316815323215963695008484184300742578505313703324240777822320776232984428015547602377740144324499031296565413952183154202986838836029112261720646593537969864508901422396003267893407354594773088956814856734616544386907115132696)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1889954889749456491217916761887498084454288540248419883239537607260808776628942922,28559851265248772509883690526357627,1889954889749159926865051424053153014056782597715818679822952933449434310304184691,1889954889749159926863443799435923016093488983395767213825236298573208718109948292,4679301658193446640140631791629481495206367848407590462282163206363543486910528516951760641132938281881811361,69727028324117907273104026968931619574373926612978658579736782460316134791059788112778443978445011416,55317554211150247860205751143425800232016461824621903590333623254643190090011417138344910894794347070750896273919]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 788068848583370290553911689630700193252021555667044562925776384702035156138449421079724116381809933959237789740806686181312719266922476196705021234326656886666981138328030574802821398346668914337351601325015821586422169350619383625179583705753314348083933433457486840862455809374912990178334274954590190264348574659545768239068014786443969087905644580423488015945808928785329684356383076275193713938622299430728509433436417549720987546316190350744851243658607369535729303995434396589952537823356701061280188899821036198880918652695292767507050984374903138129553085975428239075267346918467709514093075290205495912334046337897145507964697778990088707360958605136827912380726118813888159555838128439123363389473400067029357936690286644336988204081328518108148032807531543962009671323351698619350029518394336999568640162087002805238616414772800239678507632841999047786511498775523510533463223628943773288246403332255353946903521705037501070818492806208285445817319059531279772758003887122995475491454564285592984575985643478325214445791347497855346499900531802806365165838620662325965882620206354043755326218437012478089420068994145064947594166099191294807890172502346245517899903291374822977405235153662585645181713636787257465234298999081513060054400803122643353366333339099798069795028396579385715426465739038586963562860234257708163390226634988974631825569060483672994704398785497011412951677793912974372653325581014612590996547695233925746357673541991773836444071893366099390972213042396820333366555147848564732573250666859654540344204760467495883688506819487231548847055200262570873043557637733327690605607873172834535979945029102633233178085725278867574179270407566514061809274249797455296887134362711385379815474014353377146635311954555167915965360148796231860057085381023573419630565496518814944096327650852503004366857875941105605596732592749105203072890149084260366975437621554383478751286084362749855972447248779978671317657267903248578778779612525715216215945512086287918169308652410999149906573884100989069441733600659870604138480738324675871668391775009305253865877050863707626637390924267059414605201986623517799294010111043949909807734516991569959203237846343450070007229405827577924514536980190912948953642165679791779593004845713265508839615941901078255750768123619571985749725011800013908317519303913963436681281814285627557786099659381531969191488838156731466400207740843325960400472375764179806635731218531899463499682275704949074710650203311581948986663385853750826465188734023935256946660196626702122702720020341386560494107562064716758680261521782069567099689080123272842648618289909445274545398297105521599341594062486383107012818464601435172492692253618238284700107569331335711166778054974168728)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [230707384002582998884697729423330223282128390322859765458236493873177560201849,26611551472500956498200073198615230,6228294053515541583762624454684417060231606193436290312448659353418465,8511600137222213436911299223442900133876545557062443662287054743104299694511261507463627535399657,1039013688625758481613546824770471419940928337801972168520601551010895859700144990953796647785,8511600137222213481378175588519701873160470284741464062915255163032921373259688436261540025449459,17022931295171428464650011311254189598136581968313070244490731840570494715894714681968408042552319]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 8300720352366907456682961969865479305643763511340230246378538163549329388776678426528547379445537990412090181590118087496889301226744411491858080670573071237101638290293695966791641697524659474211584664181064722171587134343483107166252364907646138685754578773123319251918911037543603641812111394216783224018934911006649916047185763585357592231120772673422128471627681552700639568350641124707777768491293739939462119284130308007146745062211071492824694716172659312681554297158569289058812888090321661757856327989930981315583797354517011228653919459743005879387879858531584322316419937427207685415755139165065465195880189650071136915996617746103042718557603967462092512530231738264494566085299595436548318977797591134420775313841941740112074469662561602985444134080922112261718028254655095212658926556977182266024966578669785923624821492215930041203372579260155385800975052417201185640478754515303467309957544953443968576379950389978620645403251213991277111902548072514479226145794832681457615997611682629924726726568311463693530295359376556732460380995330216706236721616110029973991770337742727325625133409025825605308183047190973373829810665979216788446233563123268377831265666130566579216326858989805366328268829040275149400478658839118739922399433194886730778393619125492427413339641537461148081616635583248902553035422708379116867596964873449693361933064823967900072309413377845566573357010593102319271591982311469516146076771563364941507812641916552157538582637743895375036922522731691991397030535323779305767486729103690076327818208584062437537170190018897355302291357712250233761462583172730617340075596863758738621781945438098538467580649138962081337757104292037389187017953326766133386426281115259546762237123275887805544359963129241643530052360273368177741218765135959974205138818109144532438443018879263664977647525863817259964830464381180745171143391604486202585528195932708314198365387240761994587559054204755327732005191806807016720606447444487434262267237974018660045995023758009704067784801063818311109705560663476926241343644235906901276192503768080214162816956122715671945671429381538302230763795424016733302340579868077796317424669468878527262527831039525396728319724317088894421999094864065620288954585906136888805849397857452943468827131217854989927454552967842790901675988229519478377504804107002698349858480212797892508636141445294397212645907572401593918149323131680581545908213571302492075713332770838882052512812028882369109157874101429115731194634019590777863169597425483162285381609417715234922551207107861986059011031611166877060991394411332929547019020697506411045232440966911023321757332573568735135303817565247127170032628363491734662592252857727875505749804741183791591434937873)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3451292827682053394055412704179762562339258840976456822905559336664083,60129149354797698769456150253318741838784287214280834495270332644067046161888362524626497292224061059421236739147,15482510456826664233409566056288352905823712614204721494818718003132731898733512473953,3054542023950566955158897568268545525955939,421300394004156906627063621471270901913381873967362950788989336938,36348613611995264102502930590776683,13732668690003615902810059699139143446690659744077180910958,1047163324561588172374718566892013521200781503468120041280057839255283214618342108204632227215,1039013688625810363706530719815877057876698694614120862676925793038520296280327445546218405302,5649161709250381174034937592546024119677388653341666340249068502008851754374381473587834709027123146176141683636918402536,20446768576709662863134402027994603,5649171581095503619611772657593946624789716031798576064490398087258043146005922382636019344525031135034460915109399215615]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 29774882665586742107670120288657260997195296963934066088620636264255103984751702979410644009019380308828443807781011605039103771105185096343786629133543110092648669044791797458442211058818526743471808185132242260759253578704364464917701894245865949386076504698865691794504616878883709663097503694114263767752994231505892222818968366455005982938974822473942933815243254986626069271228389052175971700597496184965222953224350370403608641853047791012245940341608956527668303472395995464058048781430883085159228789033170094283327518909142686406103449303397778733748321115294864490709960059771719715702819007729628487464323827984522669914084525463986511758950123475705293599822877573753431101282456172305786697718397383491826281540030114614616391024230049681148637324980971872209333464905385393406627859524388180631851260334852968271126661509102694542084552940898827173730056677679040826112244143469867784145832224794240761295269184226986744878583289773644849809383617948789543381952991982891121372603079883712376354587296140757502298073986216353640924251603473656562486824569086460522486403277726679781014936966473056203139124183957455058325523882255162051242771376220941117235667036822297549743345452295816797864372360602228677841219261789844244685515973365700997941417481324851831940769296671210654176096983698866013441357779968178855980148131400000325650344285549797884946689102992733691195271830223284876940345024783002488918378728671480801926466053918787225503094764866234503629561994071930929709460579831806837318547304222030549187966436818083019445670925161376379079139397381342153569792550027148616863534662570859217842457118786245363530594782364365899472383851476063897590717060114774188766636704998042456618771527809441607437007961358492915413827881363589260140313840984971340439093701047922748544922260567212925771255782254486549184524105397840366350236214442149116731605664924000172532633585504910801732084609525123103188389559679009694954964262035335523729395977943655547664680034476459098865443433989548778247698507425517644111403826965630693895791674405499071679238589597686882761588029851360874530128033083604069119707592728626302676175993192592965209786480117296131497805710759392704070295587134826500415386007936868503073149731704588985243031120640364510275779962243824283062493345120572633237225633085375615560376129151690745687094932411242423719815439789771152266635549817914448261484825020364622561852996328141704618718267222073867232643343772518845337714872620822316182665310766665302331265090601624705436232578281229750918260535383489723975931434202086910157365893268869543694762864425130477903392153260791179999165258149420604773355339720965985697435678313177686838664645179541675739497196154214483056693835152680183400656)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [126832725662324032737483049593146420326749123828808453081648287131226539987041226365976168,1043089252608919200202181675457601100864504226251588506258440692128125127301165106632983691033,2744207168724462022501057759140723482640155,50624041432925702289488633008508973278406666791256462777761600,15482510456826664152524786327288381387907993064216569369633244047248939148046309113674,167502930858523630740058309436108095311,2439311509019947377467205421002729650143057,167502930462358637881150565073185849207,15482510456826664152524786327288381385715651361673972740067131476129194333582521384879,15482510456826664152524786327778794929319471632666202930910478457998552228292183834563,159161406583497162194816498258235890675226880738867444120843701862112670527917326759739340,69727028324124372475177350575782675875940747194246783403374602682311501180538860120405219128150966271]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 9041823516445967865615883089990457177645866019976571271649061796565387598004887813833998499430619282908178544957310657881384639460466240209398514616305655898040528112006190301528183370079473158879820552898230584780581674459301245941467546483303741903214518836188117313374882340718224758529198797172621676613303371753422524560216582613341149003586132425542443925054979514758282468908328887401956340853851441950737846001267504977808219084591111537765144343909378369252114884101128350442175833459556368053579968577674196956216127288478240392573337594036298515335239904584314918781052780637238419688410958556000132626557862339808912062501689369286360994295930294780663226237058998756926271061214851716520112274768968350975771893616711510252979400510248572072211492568957595847817681319696964342504175781276811727399616074961192988865036059435193162060325463626503714432955065586484197027672054434655573813640574361288284226698873127256068294263291354897250132042567751625067996073984319996309760758440045684637042500046749343353054455699411876514196594628712772796851410364910149344228254952901263582311110056377116200543924435931876851265369061013808551664953081358110478014522972601662403859571812778864075661730768445469853299407583636819884238391213946228012743556180361537876057625835553434393672524802564293783993898230853803384746876180186675659529019416631843652399438776022554256943981246056041151356546731229042593917168348904019943155294572505780561260806719954777053947358023484520240638045561430646662288536847403105105986703141570226638759271466924051037125860787158121253640612863485740313699106257438879499941042632166435280630672934576073840572957323000048228045863977394444637256990987441134273235963658370844574486437679870249873698260026123348425830819145896063088969059483473897078689530529094344912030758104609202298192074045054411903787644048347870440583104521540659997458430073061521152937278763383448025483120961316355568159075300808242342249072219651554128971616488599332744623560231486055502254081103076121425567370127559613527084447605345186888375742764463031523898741021145677561120817958191088113977096879633076987832538758003399562444512959669174092838421061390509091584444464700360475120667747415707868304985655521860095878250245781266157911125940939681614761134130837724948158489164056683753924576450396592016064627293692083313021107835980485691917303303637407058496593689447409282163764861747541522191453849735399901214135551466765955842503036186541309294295646087457996384834572252742968926073159055123857571100876500207374544850084369309400395098385205474369973051168417247598988207967368975534314570935289121080609137455832618374099816210508812798227490960881250675270281101320895297374137688428422)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1889954889749348651431248330967819993373492597860592375496476010269666046751391817,70713415545555692187499663986091364583124602340280393631318097,1889954889749348651431248429047534608790379532794802113116263761868969866501931184,126832725662324032737482991999482259026847537169601735582069774375865177046388022219751654,1039013688625758476185460670459758665947935024493377417888315591756464159030620625269596209602,8511600137222213436911293812406342991445483720649747807341095285130817624270003381953938973639149,5507244102251172539862936725569939064098709574740154956534112189313648444685204526862336057720916890597687297573906687804517226287885688918849341323167212116171310963316352112951323169343216242976815939242279423]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 21369848770413719336595984680826354297236404623938229266995068937925802798192277439317765501467870378622241730496870190035908316985852511214677158423476830227506856468205569043611123758488158007505473327580910435416390675045501045179617055396746414618854804224827503871909063339705066464019090618986025395723322448324934217924593455225582931039443010317340434714956293056517656110206273611881904675457842892800200955013196843771242600354748987216610200528278507758345396416163879700692633609152468767931981498639393738609291383053706188216843244752114640492184527211173945919547438591536583912140440566614588924030184674995414059972306308285451881374196883732705737632679231428815570861927549773320995218787990619036947915140778961545218910159819565741223591621387637854916981403455646473838888116570074263067723759961178286441869684974354135143377476786745554373464022446885576270152973854841373087158369944840332763665836445646973583254253914305368054858455932618020056392255683032808852188729421277661270369818601859163844588007471959569130110223931041432229121377544155239135214574167380229776938750380896063955003290208575686843217884231032261196130969974223314856838764102011911728893826494392369204028133854628188121445294624826616385184028679536775229636985820957658565597916783836796484997817102217816594558040326574032035049111174422840403641941020046195526970488221953376013122716420170505463035150760145781834380658378298699020485137535189818008894486907218798030091353133132871907891802706384210301349209398472307210715735303194753275464503008492091536464066942784753820387119558111728868333075015281253346594880964059439340393144216361914546421485125494648796101919362237614677424463691140751362122771842776952941936730443145762913127388640342918494230126109125418543627874437894740847942071927829636698692519136687496354400294116426678704535618580071951435538874870523624947357873432614374503326662894033309458830426065715271506945120909610715439810652589243763499371454394848427732556357680203772379756408020233445884548020022894946032695554131971838924219505449950253599526786279869126163075808819641384980468076258649808619144349392747905854944031349784929568450828286517351688722823523476044916691570185561320675842571444873488692247614782668893725567862279949575233056878029005345759202872736981627162790413328578440307032409096694643333521950188300603682403753202015964472934587611286763923679596770431891965591625356564524243084612129737046349692686534978020821150577799434031021105770527577890343879492110325702291136848702147616989332295730989659541811354726515913436849400943908886631143700053935737210815766963298846964169442976992392576792427006508274110103308)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1889954889749348651431247472755346581739895599627520674199905609004281280585646932,1889954889749348651431247472755346581739895599627115016101894409673530878017520596,1889954889749348651431247963168890185560166591857305859422271941772276722686870510,4991675297235109457012913390576,1904778991159379388363447227374162788763863503630019854134484094944811931637236722,45058914230434914643732410148883311972368999603801722018590781443551282169,26472050623986153823871877939610685255181073635945984819739100092134344835218289738751]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 556679379721524388477338086419419012371392340654959183321010150559416438823875601519538904935724791696347500192126557327840462833691082572900904678798991111875371038495064137739889123540892796471720411202345492432050407224559677829798810128645697503695215532310929436288609694060717759528155526125656814210371005754347617162139735361616246980631924989663761012368502291648908007678826675331466060333662062111574232764515086876611355266873463549714132971749819052846331011619587526719083033184270823577158139212169497743881787827880417002662588695530669257646120213974558139326261609841471108468897889434442840732913216014122884066539778285373748541093055251099867384468276149033182472026076316743354965526387431750284768322503932066338380535543101816592266209626910411574954560063791134827352208815647012738430719561351243270764149506804182041734926190940649297297548066923240521837944158620897173077578809674093751637198129618375698895623929550739452096509337304307357788843495326409825663220186822781119113899817477324775423527321362001771416381740671939892483914544397685167882392471236923751863705430211537217326208730982204000560258091118596965178588825867208009241766326472402206196673798213452462577892425223807523489671745535746433184566908380498413578287937935446533112396880179294333997621508397065071876792734677501532622090211627063251980653351113458007136809957864052233159668204156706136917756840265458720301106556745454018174076745169501215033245939908826410671930451221658139411692353698047182921853700596806899250389217978776811501909560819663557033016153038053602470189396086767576586426008566127744743568928694608430445474566232188170981011127226223746315753428290096390819697519716275155749990703816069755282440415552254226079457512301343168414787306153423623459917479462295294988012466997473243310512209738064781695986685734749155430653297372710825462078326342470386816139128534317291110869033778948353922941225620427349004428863040731799179781537569453553276062489276944797781034665620743332484066175103022619490533634173042242730567002310053174623528329945484113464310572473309119422511915505789712698172916152919900040972917296464795962043876843022085063538681034636874857817641841059230766153410394812954397716459066081501019419116383339795105934229471896840488524400342964180174588459618540293176646490165091996300909582114397083966649278275546194129045313463255549819016642977504927459767859017064927130943469873219942964979478965116860899826655133347612816453151368105565663664848210485846129175220107607340274559441130933827734764497435346555457163316280133800599865010059954237327695214067326712230734941773743116486524693930150049159334957213634573836215129030802253803572185253003167373246752)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [244598397121478144435915899863557391557,3437807917633399350702928847826951283771787460335212631536481488454854,2545509398561291597884387804360,206045106079863439670147307086117815500,51428270752440096637724135051249158324967955784402350854423767,419654286771383587436683105188241382021364711525132957282968323292,11463955210739044098345037940708088165239801053,571203816031259458854981761193762066633140623643313910225250152992679636425020000128682322242153710994751,2608864557410326756326280522585299706312362907323241780793189563479825033061320048,3437807917633399350707313575817176040029218022823652482798244455368113,1039013688625758476185461047922054292898500300560443283488716789257602202573095810213154506204,15482510456826664219929592723399665846259381066273677488658936864699177249225689908709,126832725662324033289663223590089792917288727581381350778127701992741199445956471350740468,362858913065887111215740214035998673635762661484939434925374121075540713353938454161993807880967588632850678127495519268723869183]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 753984077670998277755655359347873007689802600787604814399833203072394881836638978119673765532439387987466592137136674088419107041813993648032918478767603176903331703907142261157326000320024378276983736071121152143732887831233229760099014308108565178452463166509209466140508357992765584613479959301747783927313132551494460959351707829844762772527777066126410689222443809389232722979073126128936993977061146093754048806209080797431184567785402649440822367799604528657222298538759768144038582040897803215989223749729185717789415517084987172978010251978834042730631206790284642163760555799427553246567436573472926159545187834479387886445714784184491789129728832827713842547655650843628554252451916470799569238010598067376973284583534985978186651173681162855132274147074087114217569067106648808378995396431831817342577752530748837444874649667866317879514841156457485957146996889441202075748817565190637893066608705405495604500851930057714834304744863056612574649057733902592606866779813668085784786460893285443417794956589067177348465645363382943242150694297251860365776263263358935578802352750999960432806834903371199978568181804732981506328348563867956586978570762926221287840417507355582351167817152811141564271265877783559181347354573692194690921213854302398429001566075405762765627719667409946653503924384724604760627221168111021173475862972973306246319286515712964435838708485921236603506384228708406835200424701926710947780949564199492307907625307698781000584400249522233348471445328146623733106175247178974552644478520437374289515412322445692721358318959555261587595858902083122231529688103628530109208099017721640532638666031551998681479563875165754494004137622561132178699922692556731499597763672705221429588571315537065655235090060547016101455562720368744603432168513556391074851034319319910662159547905223973372996973160484058950073593232561518855655543578682814456792086362255834763085562036187537385083336479138761440510879488548638675534722963231964938289834121689642028836072639044749169396102535869125105675130929130275715434166971234936081836487275911425314048411871479516537393497820262404918529803049962444561987976362007207552551406636408520768531235185318529407313969515952866111800433988810560211320972218338267986595495816898994210614641542332117928456087767759953635944485552195659003266193854539207657307728094961222417195196732397413581855383199331987807046875638737800293344261383754007630857629732893944388047026256459632430039455554381258539715183856831348449296754927247491566619036641265776722373605613418273883201160423246524630929852580915974050715534678572977209800747243300651841910340845887223640843113386072169547652943872187180857563260539819337455244708630182931106042192089904996323504598768839259741022774378123382502878074544042155724)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3437807917633399350702928847826951282635903196679298138980232537950048,22123711415636600998744721560249719322057262978,1039013688625654723754215974513177014096031523657951697650203344913553857829021655402987767727,332934946894819914722997591051429786592350005647520115123250803318508128159706,126832725662311367645886170153025269650075196707703702238320730141309963206273131851401200,314022618778178544066792505200951385001702944846195571846684958527659349938678273278968658141266139413554635051485183]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 16552518312673544459214643736571422910205827045445317109231551200875782107095418855897127494822008981669245943876472779652660892064951769322820902360934853759759616370469105932970353349034459474849944922116767254967713690067149034452751337414798458401992961252989119912435111210460605740557506569934758468347216202043363327391731995466300300541243704375264599970821963473596433643669164295174207836139933361542254724295675210705030655604220416813614710339780806214065078394234455260606366840222828586682389433546455304787973080425059480358873639125686936247793134078003002070852371316337007765661947006941366873992754461519325553373626676390718238989075467415245141178315739006863957515195026402824854105949449580332524653330958428976733160771151102650126326700100109000815142505629941106640703570363336067622483955148723186469633182856835714138085756752754090656637103485244553307757337253750156566599875100517977116586723249481399960919260004870193524792987593494278577543137460454651126768217265681385155571044150151003941802417964837848497608062178981287502050900734231260320001550245907802795108879383793256387665560129663498600796035606098216379216353333621758405866265588413016121945190308359726924097392372092764425979368088649156968008368858247344985399433476286790739843667102913211346410757559899413178080528123989657751067175274437243524090564270037491906262182278616027229293514488585918874520926042470251168519422951990536726794411617146225289383208270917164867829228345410810616837264858429481788946868689209259282094193307624975958120893464972768328152708676397736961246918855378615930643536655223562777230853272215112007899096346237557352059762235939368326851882069583164806427457113644147502776188979849764360975382893168712566077900222960728777109722465080289447276235779577441793875050208487904883084424297885618829521821503453214612219670357506037276544301905999011553918035502149008738597568088224906893993055819488174743145705339140416285019901683049556861630169464839650709800204906921664107693302292857502794442427746640179000643951729030344727680266514129773619246318412250904564110346758926364276619800220200221465656225306245439490283182340919709248724940409205916876108224571635735069453780124219408860814600507301556031608809330539825169683700583645553772058878423970166001174462946515173318394108529292489671016393972462549333217534132733389980681669096910931312399767079989932341900049524877263498457979951091317737710224818237802463747745977224138250902334837520756579173838755960672102190983181980092355180114651651142674250330892659621594098321317254393658904086092383539029328188736323088022955052200240146684860311716665609800302754103439651300878503916459544169933281304281676778971919650958527832657542984503008)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [28162522461252807480988326502387798741566391749896555244339150625660061827,169497016518486150876903873717513636206,28162522461252807480988326502387798741566391749896556130251240524965071324,332934946894819914722997591053257511105442803472929944052404251472188554725860,233962301257905187880734042928320629222,28162522461252807481018261709897507192637137428254315963879343642218973684,136962583359871929389641286132639738717508744163783528065158562145423023644640595596805607110490264161036269205534011611618824896447030348287]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 10425756049104495353962001297137172115641097592528752441429845983451184019796685745048088370506542936052380363835564612947980975948440721721308925793752138981892769118820003070827482658439373793769965408896583308667077292945628874205846704586456942667956461320441850637243143712067818552704233831989174161742015409050937992412377562045259813581371047259693081268220287636805500678289752953701885017877307462529346808666662228315498067975757939211635211538198333502278461425528784182822645671518878574073673746823607285322881169159420702009255515834756129070082124089008782148837731616007917411902530188127510405538166868332597748431458641400360583529996969019400858347017271820332296138715283603593373430744208767818566593781376413353086656474328209350059401769793648633934092695248652581920896666995693516544855416892282027392016726291129865947446654838220160290194974814340541759243175135751343270099618176179577115454301734148109262730287459107480301417871651180625464976652115332235783848174480443629023983609474100845033205219802349980228986610795870327998700125451931750212827464114546168220686077590209446351837879196674287934252935750140936573707408611283766858186949987036856280487062781019756121104894336482686267611480640147143899368596339775837021736279993453040371260952050935381272497882887088748097692023465096986741452437794426283863593685573878769944168267437069078578813730259765148831444798957513680285654634307579327307355642582819730378953247781213496308182141671297356469114737511268234605407265120021390213398128763353312516033238374649634762203026114552664515125356813780622693288474001753646734579497331736697849345789963182091979927437364108942400632859689727352417575459665018060387283327294468593728324329091484837158178099073652357414980782170344440479459450093575126741596931081458421436705962398091160453506293118667864230662501897433970373928271294878148424391495949661095628925980741109152165502154358576873698702885350166850126137295804549712114235942998030415034607790977392148544629290452772995754046752782806754459705485817871785917151371646766368016180166479909187380977816968390222890503353325716944689112479145043851263582375593081321139602313276691697972746123213268571035318515938352537066437667692909987487901400615517001721673634715665703113066889970046577886916864957158098260774965390036871937469822453269879206467450053079471679941053008759027408621828525490743187409286947528518507144461345124105361607963028233912382572547047168673912586063148171963954692731697298491700994576427553032603990989203082523835329508990640064666065067792568963169760543253933819488556849569831440049256595785149126837822782748508084145016561129635672280650449365051187955928557774355698104523174851293702837115173655806061)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [3437807917633399350706582824998510588570116180407294341288416489097764,1003517202827607377310143234777926351356298263580352523268193817957691317837280571272875588546721693321797,1889954889749159926861836861391662198851577583529956531900764653256088469043792529,28162522461256624032525957166072816907341152451891385609314559937000622952,230707384002582998884697789288264745232845063043199969981079024291396240657263,230707384002582998884697789288264745232845063043199969982998458478969825119093,15482510456825118120865335622446815583825647668837532910264324487749349295738687966155,15482510456825118120875210257219200622672673373105796951055116086276510605202214210555,145462520493513629337590956336247049672912106736592327672226673774883250838179212078718509685301365759]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 135443237989601407099603806719642703800020031502782767144720665758968191073110833117773884027542796874186185477430701356628385377891648814687226080798726981560400335997605375223238311463961903746780024842754732455690489756020719281362290290648417789212785744396511175252648280118072754614771328367384152818109866117529262865891096573658753904615118761075487091154564490385299357568712693069522583277596029881969485982210917383595988861920543796378094319068114389459836632453098357378971439049806857327631291306039220916149627710822240468441632643200370973094125597066076003661699652264439636166209363426494832630146944711372536829209171937219210093253267978657964262899528694479991740487369787831470743740224798010649630554264170148134048522464868049362308397531841248190597719099201034484141450891838793346691431513095897465089635050781044118656560090098544560568424295323411048034920295701863423210094705647546143576551442847939419951692657647867350899442155952370564589639227736257712296009796805156384079833293728013568854802368303815285029443459739240717206855338962326245317415472494995390849709795033318584300219257629584213903087106658061923559709309456490859716853692447310624320560034744262689312646511432278573202126392191722401001597078419865212470765803460876339272558618250829327893485319511791377691139829900702031894996364807305586675880162382205840265855796128736760407718658815758891087614955299624610874231832066886676386728320432896654707111224322393821461639528870845060267103355616834816005850291919319748467108428404661877376915736518643256701432835703217258011152247632965605633828966524075882420470618352257073331066754999513701767834871172465827048529291809787900257419143295217837509341996632773660882549439190585632532964211675691645403595371886064524581814161214233391474893956479556571902773336777835416146999951145779448086025956133895689277582533329599948241797012222056592525794309798570060044537686969707432464049343833586829850409840945138855881603607607907195885086094374694026497535230707761147458373819118941898456213694189709809721414282173319850760562464581412766375836807630982693052136057003084300167052643459282068282593704022636064186971698053412192043247071720540196929315635017387912568757250915812465790734024482614707463449360504702444465570850769602767724145809947730194404975560005471239843933042992029348919671282163000241551635679437764029968034288535897376625743093222881069807090461876271876353284290779504472004374908555565344523544543996485279810724875421363605619671942728207947388127560113700078870063390099189251162504858380714108558016144350126401282394737727057694985419316822450783607992438004741306133534490336880381949038804224447794632093893509952533004625872)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [28162522461252807481042210606477630033306282109765621335580935580834450919,1774681917166905277568741264036850050844488820554301259917677971004150901576702491968756281779596350405698654964500751165310302801407]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 460999656575417047441354745994345513083186463694356833135004535643820438900746882426646683427001174119941542476138391045583647736655380885320874942519620669081179017228599693636021999327845325820620232335207101944296828981987644450430050769365327614514535211939791717237865733653342712308156875851006345829915609675960825299724848156525893972347546282095718732099492090276759699253325206776243521993511509946900451720456898045334465737696752521517394665027288365219790106617139026519817842306999913046061629787767629054160498610146143951193468344574230737042880304963608624157006142703521935040493958050590118134485423585997874137224846930154853170413211411002030669724897955182802267210518799504882648342948099547450106581665151869308421846331683157121512209490621294750257783541056796522432767813232307852530570031239657376585029773883177336044067412372848799810613182699407409522801604291162192138473140807634633481556703033067268518576990311116363650396799569075473647091730227220031497275570189758623992397485903906035675881062911081982743895900870124492454284174912818339746658630768925347612783179977428469514681332210752478974115956780185107483684951798073235454782504232287192473530150339365167825886246709376430353406426316930828543016967146835802031726838537581907721991152391754993146378449408970969784273554406349135385058852418975105460629303759336552830189495963390087920709548265471721219330198529979989377545671797545921363243290511101587591749244889340624494559495698069951425276028274081744401197691529655426159410593966796811545111808536596437656886799407973175840219961012148973492826669266648303388939103041993143178443738274902703903130933962134307682693909707219103984968113138776560636405994322510423663964716531505106798354602581710568164488682051280692116123026701819472470841788102773873877049645230961711827742289410162309875691159978978070266937083508698790064742098121777252232486574169333620538109669299618349049104226637498552245492691430536590119407912811720230254244767787824589336873479264178536766140045369582826000914837363973333447912222882730217695664272918959537030437231321700487380809464961988922693145966938357853008606188807207179438116241322765846107116142496624438604086147937215519779202855351972491934134399468339549071030540472837452988384118593999852782520123201309702289088806134573122354156453764481254205630919300125897344206672985310891855553693528448702565243722235977699855010967682369358177524271220882593890708280159847270847907497487437456249342268675512703461541868829206934505057729168285621966744828329723803632651630228882232596084724953952713637403965927565551808856572211737808800545419105228545160453344670211804122607066389962785)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [419654286820483319177603619119500888993640526937994450586688409302]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 215 s31 19968 (Replay.Compact.unpack 215 19968 123967056577032993642901832025920516240993908376255515863484566340726493628908371144679955280981262803012531609055537911056153029138672044142575781170374773388915341155565259951179015956936121033073495809318307970589145606058351753698298040463970899541386306421226797832170293985857575990591800883028253987176010879951690514734943217085507811855212760385487859999957255176005801589076265756806844107904733309226693390526394078994122136768203739479478809620691985295150335101505219231981403935215518677627839108318424046898063317493384447358139458841828652138992190533454168945613791924039694382481652564986633860461831823341779721596340800671636927128534589609861704183334226502357288315271980452109488384862147468859419474399172803082548541129042536657740566758895210531223083143265149089675524350265874240583585494752364584412491508636438517176323869558199020785285701541653280654049568884934750466503182499886002357876011970337564080787114524182337399209721787326541575336511488645654774912066934814160280040288688348236701130092309295926331762491842275944835990422719230528286862613841369730962309750200473143801414112271360)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 68751553227296011037101042847734503152985981245830353916000825658238077763592 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))))))))) 20182
  rw [show get s32 20182 = 68751553227296011037101042847734503152985981245830353916000825658238077763592 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 68751553227296011037101042847734503152985981245830353916000825658238077763592)
    (b1 : f 1 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b126 : f 126 = false)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 68751553227296011037101042847734503152985981245830353916000825658238077763592 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (68751553227296011037101042847734503152985981245830353916000825658238077763592 : Nat).testBit z.val → z.val=3 ∨ z.val=27 ∨ z.val=45 ∨ z.val=99 ∨ z.val=123 ∨ z.val=124 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=168 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=252 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b13,b22,b49,b61,b62,b65,b76,b77,b84,b86,b112,b113,b125,b126,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5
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
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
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
  have b84 : total t p u 84 = false := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b126 : total t p u 126 = false := by
    have eq : total t p u 126 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b13 b22 b49 b61 b62 b65 b76 b77 b84 b86 b112 b113 b125 b126 b127

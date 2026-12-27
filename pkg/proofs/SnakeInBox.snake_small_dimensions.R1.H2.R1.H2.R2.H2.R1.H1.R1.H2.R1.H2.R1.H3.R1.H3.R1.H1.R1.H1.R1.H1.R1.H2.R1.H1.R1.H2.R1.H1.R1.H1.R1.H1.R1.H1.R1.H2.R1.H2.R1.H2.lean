import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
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
namespace Replay.Compact

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

def revLow : Nat → Nat → Nat → Nat
 | 0,_,acc => acc
 | n+1,v,acc => revLow n (v/2) (2*acc+v%2)
def heapKey (i : Nat) : Nat := 2^(i.log2) + revLow (i.log2) i 0

def runHeap : Nat → Replay.Store → Nat → Nat → Replay.Store
 | 0,s,_,_ => s
 | n+1,s,i,c =>
   let w := word i c
   let a := Replay.get s (heapKey (w%32768))
   let b := Replay.get s (heapKey ((w/32768)%32768))
   runHeap n (Replay.put 15 s (heapKey i) (Replay.combine a b)) (i+1) (tailCode c)

theorem runHeap_sound {f : Nat → Bool} (n : Nat) {s : Replay.Store} (h : Replay.Good f s) (i c : Nat) :
    Replay.Good f (runHeap n s i c) := by
  induction n generalizing s i c with
  | zero => exact h
  | succ n ih => exact ih (Replay.insert 15 h (heapKey i) (Replay.sound (h _) (h _))) _ _

def run (s : Replay.Store) (i c n k : Nat) : Nat := Replay.get (runHeap n s i c) (heapKey k)
theorem run_sound (f : Nat → Bool) (s : Replay.Store) (i c n k : Nat) (h : Replay.Claims f s) :
    Replay.Sat f (run s i c n k) :=
  (runHeap_sound n (Replay.init h) i c) (heapKey k)
end Replay.Compact

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


namespace CertH5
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
end CertH5
namespace Q7.OrbitH5
open Wedge
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat + (adjacent 60 z).toNat
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def allowance : Nat := 1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) +
      (l.filter w.contains).countP (adjacent 60) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 12 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      rcases Bool.eq_false_or_eq_true (adjacent 60 z) with e|e <;>

      simp only [a,b,c,e,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 5 w d)
    (sub : [0, 12, 48, 60] ⊆ d) (b : Bool) : PoolCut w b := by
  have nine : missing w (columns true) ≤ 9 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 17 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0, 12, 48, 60]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 12 (by decide)
  have h2 := bound 48 (by decide)
  have h3 := bound 60 (by decide)

  unfold PoolCut
  omega
end Q7.OrbitH5

namespace CertH5
open Wedge Q7.OrbitH5
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 12, 31, 48, 60]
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

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (f (endpoint x s) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x s i, x < 64 → s < 2 → i < 6 → f (endpoint x s) = true → f (digit x s i) = true
  conflict : ∀ k, k < 12 → f (257+2*k) = true → f (258+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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

namespace Model
variable {f : Assignment} (m : Model f)
include m
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| pos (endpoint x s) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with b|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
theorem bitC (x s i : Nat) (h : x < 64 ∧ s < 2 ∧ i < 6) : Valid f (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : f (endpoint x s)
  · exact right (posOk (m.bit x s i h.1 h.2.1 h.2.2 a))
  exact left (negOk a)
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : f (257+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end CertH5
open Wedge
namespace Q7.OrbitH5
open Wedge CertH5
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
structure Physical (t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t ports
  ne : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {t : List Nat}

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
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))

  have a : i.val+1=j.val ∨ j.val+1=i.val := (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩)
  apply (h.sh.ports _).mpr
  rcases a with a|a
  · exact ⟨i,j,a,rfl,eq.symm,dif⟩
  · exact ⟨j,i,a,eq.symm,rfl,Ne.symm dif⟩


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by
  unfold layer; exact if_neg (Ne.symm h.ne)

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
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 1000000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 1000000 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 1000000 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    assign p (endpoint x s) = true ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li]; simpa [layer,endCol] using ci))
  by_cases hi : i = 51
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li,h.endLayer]; simpa [endCol] using ci))
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := Wedge.close h.ord eq
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertH5.near at edge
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

set_option maxHeartbeats 1000000 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad t x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 1000000 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : t.contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly t x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad t) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.OrbitH5

namespace CertH5.Sinz
open Wedge Q7.OrbitH5 CertH5
def badCols : List Nat := [3, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 39, 40, 43, 45, 46, 51, 53, 54, 57, 58]
def kCap : Nat := 5
def holeVar (i : Nat) : Nat := 281 + i
def sVar (i j : Nat) : Nat := 303 + 5 * i + j
def multE1 (z : Nat) : Nat := (adjacent 31 z).toNat

theorem chargeE1 (w l : List Nat) :
    l.countP (fun z => decide (0 < multE1 z)) +
    l.countP (fun z => !w.contains z && decide (multE1 z = 0)) ≤
      missing w l + (l.filter w.contains).countP (adjacent 31) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,multE1,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 31 z) with a|a <;>
      simp only [a,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

theorem badCols_bound {p : Path} {w d} (h : Sheet p 5 w d) (hp0 : 31 ∈ d) :
    badCols.countP (fun x => !w.contains x) ≤ kCap := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE1 w (columns false)
  have cov : (columns false).countP (fun z => decide (0 < multE1 z)) = 6 := by decide +kernel
  have deg : ((columns false).filter w.contains).countP (adjacent 31) ≤ 2 :=
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
  have sub : badCols.filter (fun x => !w.contains x) ⊆
      (columns false).filter (fun z => !w.contains z && decide (multE1 z = 0)) := by
    intro x hx
    simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢
    have hm : x ∈ columns false ∧ multE1 x = 0 := by
      have : ∀ y ∈ badCols, y ∈ columns false ∧ multE1 y = 0 := by decide
      exact this x hx.1
    exact ⟨hm.1, hx.2, decide_eq_true hm.2⟩
  have nd : (badCols.filter (fun x => !w.contains x)).Nodup :=
    (show badCols.Nodup by decide).sublist List.filter_sublist
  have le1 := List.Nodup.length_le_of_subset nd sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at le1
  unfold kCap; omega

def prefCount (w : List Nat) (i : Nat) : Nat :=
  (badCols.take (i + 1)).countP (fun x => !w.contains x)

theorem prefCount_succ (w : List Nat) (i : Nat) (hi : i + 1 < badCols.length) :
    prefCount w (i + 1) = prefCount w i + (if !w.contains (badCols.getD (i + 1) 0) then 1 else 0) := by
  unfold prefCount
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  have hg : badCols.getD (i + 1) 0 = badCols[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

noncomputable def extAssign (p : Path) (w : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n
  else if n < 303 then !w.contains (badCols.getD (n - 281) 0)
  else decide (((n - 303) % 5) + 1 ≤ prefCount w ((n - 303) / 5))

theorem ext_hole (p : Path) (w : List Nat) (i : Nat) (hi : i < 22) :
    extAssign p w (holeVar i) = !w.contains (badCols.getD i 0) := by
  unfold extAssign holeVar; rw [if_neg (by omega), if_pos (by omega), show 281 + i - 281 = i by omega]

theorem ext_s (p : Path) (w : List Nat) (i j : Nat) (hj : j < 5) :
    extAssign p w (sVar i j) = decide (j + 1 ≤ prefCount w i) := by
  unfold extAssign sVar
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (303 + 5 * i + j - 303) % 5 = j := by omega
  have h2 : (303 + 5 * i + j - 303) / 5 = i := by omega
  rw [h1, h2]

structure SinzModel (p : Path) (w : List Nat) : Prop where
  ph : Physical w p
  bound : badCols.countP (fun x => !w.contains x) ≤ kCap

namespace SinzModel
variable {p : Path} {w : List Nat} (sz : SinzModel p w)
include sz

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
  refine ⟨k, tk, ?_⟩
  unfold extAssign; rw [if_pos (by omega)]; exact ek

theorem holeEC (i : Nat) (hi : i < 22) :
    Valid (extAssign p w) (pos (slot (badCols.getD i 0) 0) ||| pos (slot (badCols.getD i 0) 1) ||| pos (holeVar i)) := by
  by_cases hw : w.contains (badCols.getD i 0) = true
  · have hlt : badCols.getD i 0 < 64 := by
      have : ∀ idx < 22, badCols.getD idx 0 < 64 := by decide
      exact this i hi
    have hpr : present (assign p) (badCols.getD i 0) :=
      (sz.ph.present_iff hlt).mpr (List.contains_iff_mem.mp hw)
    rcases hpr with h0 | h1
    · apply left; apply left; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h0
    · apply left; apply right; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h1
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply posOk; rw [ext_s p w i 0 (by decide)]
    have hs := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hs
    simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scPropC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ j < 5) :
    Valid (extAssign p w) (neg (sVar (i - 1) j) ||| pos (sVar i j)) := by
  by_cases hs : j + 1 ≤ prefCount w (i - 1)
  · apply right; apply posOk; rw [ext_s p w i j h.2.2]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    simp; omega
  · apply left; apply negOk; rw [ext_s p w (i - 1) j h.2.2]; simp [hs]

theorem scIncC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ 1 ≤ j ∧ j < 5) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) (j - 1)) ||| pos (sVar i j)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · by_cases hs : j ≤ prefCount w (i - 1)
    · apply right; apply posOk; rw [ext_s p w i j h.2.2.2]
      have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
      rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
      simp; omega
    · apply left; apply right; apply negOk; rw [ext_s p w (i - 1) (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega]; simp [hs]
  · apply left; apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scCapC (i : Nat) (hi : 1 ≤ i ∧ i < 22) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) 4)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Format
theorem layer0_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 0 ↔ (s i == s 0) = true := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
theorem layer1_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 1 ↔ (s i == s 0) = false := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
end C5Format

namespace C5SharedInput
def rootMap (g : Nat → Nat) : Replay.Store → Replay.Store
  | .tip i => .tip (g i)
  | .fork l r => .fork (rootMap g l) (rootMap g r)

theorem rootMap_claims {f : Nat → Bool} {bank : Replay.Store}
    (h : Replay.Good f bank) (s : Replay.Store) :
    Replay.Claims f (rootMap (Replay.get bank) s) := by
  induction s with
  | tip i => exact h i
  | fork a b ha hb => exact ⟨ha, hb⟩

def unpackIndex : Nat → Nat → Replay.Store × Nat
  | 0, _ => (.tip 0, 0)
  | d+1, x =>
    if x % 2 = 0 then (.tip ((x >>> 1) &&& 32767), x >>> 16)
    else
      let a := unpackIndex d (x >>> 1)
      let b := unpackIndex d a.2
      (.fork a.1 b.1, b.2)
end C5SharedInput


namespace Packed33Bank.R0

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(27,false,true),(23,false,false),(3,false,false),(39,false,false),(12,false,true),(55,true,true),(11,false,true),(25,false,true),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(27,false,false),(23,false,false),(3,false,false),(39,false,false),(12,false,true),(55,true,true),(11,false,true),(25,false,true),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (27 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0


namespace Packed33Bank.R1

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,true,true),(27,false,false),(23,false,false),(3,false,false),(39,false,false),(12,false,true),(55,true,true),(11,false,true),(25,false,true),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,true,false),(27,false,false),(23,false,false),(3,false,false),(39,false,false),(12,false,true),(55,true,true),(11,false,true),(25,false,true),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1


namespace Packed33Bank.R2

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(0,false,true),(31,true,true),(27,false,false),(23,false,false),(3,false,false),(39,false,false),(12,false,true),(55,true,true),(11,false,true),(25,false,true),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(0,false,false),(31,true,true),(27,false,false),(23,false,false),(3,false,false),(39,false,false),(12,false,true),(55,true,true),(11,false,true),(25,false,true),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (0 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R2


namespace Packed33Bank.R3

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(59,false,true),(0,false,true),(31,true,true),(27,false,false),(23,false,false),(3,false,false),(39,false,false),(12,false,true),(55,true,true),(11,false,true),(25,false,true),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(59,false,false),(0,false,true),(31,true,true),(27,false,false),(23,false,false),(3,false,false),(39,false,false),(12,false,true),(55,true,true),(11,false,true),(25,false,true),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R3


namespace Packed33Bank.R4

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(21,false,true),(59,false,false),(0,false,true),(31,true,true),(27,false,false),(23,false,false),(3,false,false),(39,false,false),(12,false,true),(55,true,true),(11,false,true),(25,false,true),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(21,false,false),(59,false,false),(0,false,true),(31,true,true),(27,false,false),(23,false,false),(3,false,false),(39,false,false),(12,false,true),(55,true,true),(11,false,true),(25,false,true),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R3.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (21 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R4

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 2)) (.fork (leaf 1275109379) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 37934023614467)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 39033669476355) (.fork (leaf 83022725570691) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 40133315338247))) (.fork (leaf 40133852209159) (.fork (leaf 40133315338245) (leaf 40133852209157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 1138699)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269071143044))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))))) (.fork (.fork (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 113811198828687) (.fork (leaf 1187857) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 47832447049751) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 122713866717090412655427718))) (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 2080595987) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 10671579275))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 86322065875085) (leaf 103914386186389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351))) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 56628540137479)))) (.fork (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811084653856798556166) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 95119232770189))) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 105015105904783)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 131177380490088539141456018))) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322647) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 66524816023607) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 1531963) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735))) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 134804600693310393056346270) (leaf 4362592313)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362543137))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 55531042086981) (.fork (leaf 125907840344261) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 125907571875973) (.fork (leaf 136617030286625992707948676) (leaf 1630279))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 56630687948871) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))))) (.fork (.fork (.fork (.fork (leaf 127007486189767) (.fork (leaf 127007083520135) (leaf 1646665))) (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 57729259986953)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 59929625468997))) (.fork (leaf 59928551661581) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177109791426989342860) (leaf 1695823)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 62127843434513) (leaf 62127843418185))) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 121510330671253) (leaf 134705007206549)))))) (.fork (.fork (.fork (.fork (leaf 134704470204565) (.fork (leaf 1761367) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))) (.fork (leaf 48934106603593) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726917660) (leaf 139103322218709))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418591))) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504007363)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 64328745918563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455))))) (.fork (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129453998121) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 68727060930637) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773255855) (.fork (leaf 1974385) (leaf 62129856946257))) (.fork (leaf 62129856946225) (.fork (leaf 111225898279995991999184976) (leaf 111225344864161882050265136)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (.fork (leaf 66528306045013) (leaf 112434676557187077582389300))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 69826975162455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393785))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 141303956185305) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8523833403))) (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 16980599019)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732019293) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))) (.fork (leaf 139105067049149) (.fork (leaf 2089087) (leaf 69827243729007))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227337)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4342033))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4210987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4358513) (.fork (leaf 4243829) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4211067) (leaf 4243835)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4596271)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (leaf 4506001) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4571543) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4456871) (leaf 4473255))) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4440491)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) (.fork (.fork (.fork (.fork (leaf 4473285) (.fork (leaf 4424137) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4440525)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4587991))))) (.fork (.fork (.fork (leaf 4424157) (.fork (leaf 4489693) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4424173) (leaf 4440557))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489709) (leaf 4407799)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4407807))) (.fork (leaf 4489727) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (.fork (leaf 13691347020) (leaf 14362001419))) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))))) (.fork (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 117657408552976) (leaf 14698020880)))) (.fork (.fork (leaf 123154966773776) (.fork (leaf 15771762704) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 286739) (leaf 1335315)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13423108168) (leaf 13691543628)))))) (.fork (.fork (.fork (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 117659421818926)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 109963377180726))) (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13423304776) (leaf 13691740236)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13691805772) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 14698479688))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712)))))) (.fork (.fork (.fork (.fork (leaf 16309289056) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 97) (leaf 469803011)))) (.fork (.fork (leaf 738238467) (.fork (leaf 2348851203) (leaf 4496334851))) (.fork (leaf 738254851) (.fork (leaf 2348900355) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40134925950981) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209028) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 112711552835717) (.fork (leaf 81605370651179753903570950) (leaf 87420906365063)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 44531361898509))) (.fork (leaf 44531361898505) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))))) (.fork (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 15944596496389) (leaf 46731190542357))) (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 117110136316053))) (.fork (leaf 99516339626117) (.fork (leaf 1237015) (leaf 17044108140551)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47830836371463)))) (.fork (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710))) (.fork (leaf 118209782210711) (.fork (leaf 1253401) (leaf 13745439023113))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 3959644171) (leaf 12550643867))) (.fork (leaf 12550660251) (.fork (leaf 14698373275) (leaf 51129505521691)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 18144022454295)))) (.fork (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 34636696870935))) (.fork (leaf 34636696870927) (.fork (leaf 52231030431771) (leaf 105014032031887))))) (.fork (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 35736342700049))) (.fork (leaf 87046200935750735069642768) (.fork (leaf 124806046703747) (leaf 1351717)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 55528894275589) (leaf 88253503491431971867082756))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 99517413499013) (leaf 125906229502117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 130303739125925) (leaf 129363770408739961713229964))) (.fork (leaf 61026049810447) (.fork (leaf 61026049777679) (leaf 61027123585039)))))) (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957880799342247591950) (leaf 131404458746027))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 1482805)))) (.fork (.fork (leaf 33538661834789) (.fork (leaf 33538661834773) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 103915996995749) (.fork (leaf 99517816152213) (leaf 131781917177864399489368212))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 100617327796375) (leaf 105015642742935)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023605)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001260109979) (leaf 1548349))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 4362575921) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412128261) (leaf 55531042021381))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 112713432342661))))) (.fork (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124))) (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 118211393151111))) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 44535120453701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535120453641) (leaf 44535120437257)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 128107668906183) (leaf 59928551710733)))) (.fork (.fork (leaf 59929625501773) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))) (.fork (leaf 100344827939107644646129676) (.fork (leaf 112713566560397) (leaf 130306960629963))))) (.fork (.fork (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 121509793800333))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989293708) (leaf 61028197523471)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364644900102929465358) (leaf 131405532717255))) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131406606491847)))))) (.fork (.fork (.fork (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 101553310987325458780586000))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 64327672045651)))) (.fork (.fork (leaf 46734814781461) (.fork (leaf 102762974726248130400518164) (leaf 119311307415701))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 65426781003847) (leaf 47834326425623))))) (.fork (.fork (.fork (leaf 135804250415303) (.fork (leaf 142056975131983386175389846) (leaf 66526426882133))) (.fork (leaf 66526426882121) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622493337))) (.fork (leaf 119311307448473) (.fork (leaf 142662397308512430458568904) (leaf 68725718556749)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 123709890928845)) (.fork (leaf 123709890928797) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 69825364418639) (leaf 52232641437727))) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 123710025212121))))) (.fork (.fork (.fork (leaf 141302345490653) (.fork (leaf 141302345490649) (leaf 141302345474265))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 1876069) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 128108474425509))) (.fork (leaf 130307497681093) (.fork (leaf 146289027247455171178430628) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (.fork (leaf 66528037642343) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 147498100659037338362216648) (leaf 139104127590605))) (.fork (leaf 131407143362735) (.fork (leaf 149311710749391465442230446) (leaf 62129856946281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926084202605) (leaf 62129856913489)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 67627683438643) (leaf 138005018599635)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329300565) (.fork (leaf 139104664461525) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 151125025727869210456785108) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440148023) (.fork (leaf 113039213249465437307715638) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022))) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))) (.fork (.fork (.fork (.fork (leaf 8389615731) (.fork (leaf 8523833459) (leaf 8255332459))) (.fork (leaf 8255266875) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846119099))))) (.fork (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 141304224768245) (.fork (leaf 139105067180221) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 141304358985967) (leaf 141304358985951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 154751987681179281534091488))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4260105) (.fork (leaf 4227341) (leaf 4292879)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4243741))) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4325665)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4227369))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4292907)))))) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 4210995)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4325685) (.fork (leaf 4227389) (leaf 4243773))) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (.fork (leaf 4243781) (leaf 4211015))) (.fork (leaf 4292941) (.fork (leaf 4342095) (leaf 4292945)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4276565) (leaf 4309347))) (.fork (leaf 4227429) (.fork (leaf 4309349) (leaf 4227437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292973) (leaf 4292975)) (.fork (leaf 4309361) (.fork (leaf 4358521) (leaf 4227453)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4456839))) (.fork (leaf 4473223) (.fork (leaf 4424093) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 4456873) (leaf 4555177))) (.fork (leaf 4555181) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4538825)))))) (.fork (.fork (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4489677))) (.fork (leaf 4538829) (.fork (leaf 4489679) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4440533))) (.fork (leaf 4522457) (.fork (leaf 4440541) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4456937))) (.fork (leaf 4473321) (.fork (leaf 4407791) (leaf 4489711)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4456951) (.fork (leaf 4424189) (leaf 4440573)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4424193)) (.fork (leaf 4489729) (.fork (leaf 4522497) (leaf 9663807499)))) (.fork (.fork (leaf 286731) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 13690830859) (.fork (leaf 14362435670) (leaf 876555))))) (.fork (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9664552976))) (.fork (leaf 136349106503696) (.fork (leaf 12215017526) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 13422362659) (leaf 13690830883))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 876579)))))) (.fork (.fork (.fork (.fork (leaf 942115) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 100067235512366) (.fork (leaf 109962840309806) (leaf 15772008494)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 12214755382) (.fork (leaf 136351656640566) (leaf 13422362683)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 876603) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13690830915) (leaf 876611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 136352864600136) (.fork (leaf 117661435084876) (leaf 136353133035596)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 15772336214) (leaf 136353804124246))) (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))))) (.fork (.fork (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 38656098346) (.fork (leaf 39193231434) (leaf 39327498320)))) (.fork (.fork (leaf 39595999320) (.fork (leaf 40401535092) (leaf 40535769206))) (.fork (leaf 5538369) (.fork (leaf 5620389) (leaf 5702319)))))) (.fork (.fork (.fork (.fork (leaf 5784249) (.fork (leaf 48189956681) (leaf 48995361355))) (.fork (leaf 6062811) (.fork (leaf 50471936591) (leaf 6243057)))) (.fork (.fork (leaf 6324987) (.fork (leaf 6406917) (leaf 6488847))) (.fork (leaf 6570777) (.fork (leaf 54633194075) (leaf 6677085))))) (.fork (.fork (.fork (leaf 103915996881045) (.fork (leaf 7181475939) (leaf 148707174052606756505026732))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 4489725) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (.fork (leaf 117659287601196) (leaf 14698250284))) (.fork (leaf 136350985551916) (.fork (leaf 130) (leaf 64))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.pinC 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.conC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 5 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.holeEC 21 (by decide))⟩⟩, ⟨(sz.scStep1C 7 (by decide)), ⟨(sz.scPropC 8 0 (by decide)), (sz.scPropC 9 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 10 0 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩, ⟨(sz.scPropC 13 2 (by decide)), ⟨(sz.scIncC 14 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 17 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩, ⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scIncC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x0).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == neg 76 ||| neg 84 ||| neg 92 ||| neg 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 76 ||| neg 84 ||| neg 92 ||| neg 96) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 76 ||| neg 84 ||| neg 92 ||| neg 96)) (b76 : f 76 = true) (b84 : f 84 = true) (b92 : f 92 = true) (b96 : f 96 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [153, 169, 185, 193] := by
    by_contra hno
    have : (neg 76 ||| neg 84 ||| neg 92 ||| neg 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 153 : Nat) ||| 2 ^ 169 ||| 2 ^ 185 ||| 2 ^ 193).testBit k = false
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h185 : (2 ^ 185 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h153, h169, h185, h193]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 185/2=92 by decide, show 185%2=1 by decide] at ek; simp [b92] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek

end Packed33Bank.L0Data

open Wedge in
theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L0Proof : Packed33Bank.R0.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L0Data.link m sz extraU0 extraU1)
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (27, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 27 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b76 b84 b92 b96


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x64a024a8225002561f140f15038a0d8ae0b1403150e8a068ac0a28322a09140115e1e140e15030a0d0ac1428042a1c140c15c0828102a00141fe583f901f9437cbc17c807ca1de40de581790679413c803cb87b903b940dc835cb05720172873970672027286390239600e41f6507b203b2e1b640b6501b20eb2c1ac80aca1965f04b200b287990399606641a6505320132e1c640c6502320432c00c83f4a0fa5c0f48374a0ba403a58769036940b48334b8269006943d481d4b03520d5282a9780a9072941948094b0c520452802907c970792039286c902c9603241d250692e0524192504920092c3c481c4a06241a25c1448044a1c240c25810902094004bf0fe207e281f106f160bc403c50ee206e2e05c419c504e200e2c3d881d8a06c5c3588158a02c41cc58331013143188118b803107d141e880e8b0da205a280d178751035140a88328b04a200a287910391703220d228291009161c440c450222e084400450fc207c2c0f08370a0b840385c3b081b0a058419858261006143d0be0e8406850d420542c0508390a0c840485c1108010a1f040f0581c106c14160b80c1074141a080a0b0c8204828041078170702030286810281602041c050602f02020402800107fe60ff807f90dfc05fce03f81df906fc02fcc33f013f201f9c3df01df206f81af982be00be439f019f3813e063e411f001f30fbc07bc81de7f0dbc05bc80de075e60d7805790cbc04bce01781e79073c033cc34f014f20279c38f018f204780879801e07ee41f700f7386ee02ee407703b7306dc02dc866e7826e006e43d701d73035c0d5c82ae00ae70e5c065c812e062e608b800b90f9ce0f3807390d9c059cc06703a720d380539c3270127201381e39838e018e43473e0a3802390e1c061cc0870107200381fd9c1fb00fb21bd80bd980f6077641bb381760676413b003b30f6c076c81b606b67056c016c87360336604d818d9046cf006c0fac83d601d661b580b5901ac0eace0d5805590cac04acc02b03cb20e59c0cb034b20a58025987160316408b010b3801607e641f300f330dcc05cc80e67e1d980d9902cc0cccc133003321e980e99c0d3035320a98029987260326409338226002643e301e33038c0d8c82c600c670e8c068c814606466091801190f0cf070c030c86860286602181c19060c020ce081800190ff407f4c0fd037d20be9c07d03bd20de805e9867a027a403d03dd383ba01ba435d015d301740e74833a7c09d031d208e800e987da03da40ed036d382da00da43ad01ad302b40cb4825a700b40f34839a019a61a680a6901340e34e0c68046904340034c3f501f5207a9e1ba80ba901d40ed4c1b500b5219a809a9c03503d520ea806a986aa02aa40553872a032a4095031530454005487ca03ca703940d9482ca00ca61d280d290294ff0c940494804a078a60e2806290d140514e02281c2906140214c105000521fc9c1f900f921bc80bc980f2077241b900b9386720272403903d930764036486b2782b200b243990199302640c648232003270fa407a481d206d260b4803490ea4e0d4805490ca404a4c02903c920e480649c3490149202481c498312011241093e00481f8907c403c4c3710171203881d89c1b100b1219880989806207a241d1381a206a24151005130e44064481220222700440f8483c201c261b080b090184f0e840684814206426090801090f040704e06081a0905040104c381018120409c101000121ff00ff181fc06fc417e007e3877c037c40be033e304f800f887bc7e0ef006f10d780578c05e039e20cf004f1c31e011e200f01f7183dc01dc436e382dc00dc43ae01ae302b80cb8825c005c70f380738819c069c60a7002710e38f06380238821c001c61fb00fb103d80dd8e0bb003b10ed806d8c0b60336209b1c03603d620eb006b186ac02ac405603963832c012c43160116300580f9883cc7c0e6036620b300331874c034c40a603263824c004c43c601c6303180d18828c701180e18830c010c6083000310fe807e8e07d01bd105e801e8c3ba01ba205d1e19d009d100e80f68c1da00da21ad00ad1c05a039a20cd004d186340234401a387d403d440ea036a305a801a887540354702a80ca88254005461e500e510328fe1a500a5101280e28c18a008a208500051c3f201f2207901b9182e400e443b238364016443320132300c80f4883a401a470d48054880a4072460c9004910448f00480f8883c401c461b100b1101880e88e0d1005110c880488c02203c220e11c0c2034220a10021187040304408201023800407f841fc00fc30df005f080f87c3bc01bc205e019e18278007843dc01dc381b806b8415c005c30e700670813870c700470803807d860f6007610db005b0e03601d6106b002b0c32c012c20161e1e600e6103300d30c14c004c21c600c61c08c010c200601fa183e801e84374382e800e843b401b4302d00cd08268006870f50075081a806a860aa002a10e50fc1940094218a008a1802807c841e400e4386c802c8406403a4306900290864870490009087880388606201a2105100110e1c200c2102100410c00403f820fc1e07c01bc105e001e0c3b801b8205c019c1c138003821ec00ec181b006b04158380b007304198009830c600460803007d0707a003a086d002d0603401d4106a0f815006504128002830f20072081900690705200120871003106044008410020e1f800f8103c00dc0c170007021d800d81c0b0033020980018187a003a040d03c3500150202801c818320012041100010387c003c040e00360305800180874070680028086400240601001e0107000300e1a000a0101000e00c180008020801ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbd055e82a0a3ecb0bad0c5285914132a0e9504c183fb429491165851282fec140e041b078d854e414b60fd08c32c3794150110658200826541d2a16a50232837943b4115a587f6866961b3a0f6c88d2c4aa43d4b1c250c5245a96175a0995074a83e94294b09e507b646296175a0bdd06ee83db22e4b0f11058446c9619e609f30559829cc1ed60fab0b62478961f5a0b6907b483a62244b12e906c5470961c560d2b059582acc17660a73067983fcc08e610d08ae2c2acc13660f6b06d585b162c8a09828d62c2c9c112512c5875882fc4328a1031046d44316114e089306a384562368b088b07b5865040825154584538224a328b0fad05b4823a408f116458771810cc25a112458559837aa388b09a5098c4511608360a87069a441161c320d388fc2c412413c51785877282a02370b0449052882f423b0b0b0504574561619d208d88cc2c7084230b0b95068d82c1a2d0b095105e846a1617f60a0707038106c1e360c9b04ed8296c1e8e17c08982c278c13b6043b020d8326c17f60e47055382894135a08850c02c38b4112510058de4826b23ff31bb90c3c829c4089209db021d8106c19360bfb021382a9c2c0218f904c686ce231f308f1087cc75e4144a1e59077c83b0c1ec51d7984f18221417720893075183d8a2cf309e305718338c08a60ed30449461e62c72041b07ad826341be11bb984f183ac41e0a173907e882e6c1f360a5b020d8386c1e360b27051d8281c2c0214388b9cc3f84115d1b3985f88772438411d398cec82d022a730feb04ed844e6168209e10224458e613b611c10af4448e6144a0a450449450e6144a0cc9052287f66199a08928becc254408dd1bd98d0c8260a27b30ff1079482ca4161119d987f58246c08360d1b05cd87a0225b30f0d0e6cc28b429b30b710c6cc7d841be110d9870a837b23eb31e4904c145d661f321da9059e837b23ab30f1b05a34556617c20b408cacc38f41bd911598696826b23cb309e302228291424b304490449810ec19360aa6882cc106c164d1f99867d82bec08360e1b04ed82c9c1ff617e10ef447a6634d20d628b4cc3fac1236041b068d8391c114e1960884cc4ba408251f1984d9829aa2e330ab504be84c66132a164904c14546613660b4a8c8cc3b8c1ffa1cd10e588104a34330ab304d54486608a20b408e0cc230c0839141985d683db439a20a5d05ec45fa608920a2509b88276a3bd316010512457a613b6093b022482cb41ca20d288d74c2b4c082512e9855983daa39d30ee304d582eac15660bb307b5835ac08260fc304b1455a608260a730775445a61ac60bed07b6459a6082204488d34c3d0c082512698200836841f420a808c34c2d0c0825106985a0832841a7117a9874c834e412b20a588ed4c3eb41f320f5d074c446a6157209b905ab45aa6136a12a88d54c38ac1ed912a988c88794421a20cf304f982acc14e60e2b07b583eac3a6115298a24835aa3253042307b6444a615660e6a8f14c3eb419ba08dd049a448a614b61109078d83d3420530b4706d647f261a360bdb022446f261b5a0f4d08c4477261a360cda8ae4c278c13b6043b020d8326c17f60e470553828941b5a09ad07a6873c22e9309290a78828941e9a0e0706d68326c1e8d1e49874a8592617560bb307c5449261eda097d04c14512617660baa8c24c6e840891104982248276c0876041b064d8391c154e09ad08c4c34b411251e89872f82844115d1a8984f182f6c080e0d470453865c4089209ad049483cb4144a150987298224a321313f105124442613c60b9b052d8106c1e3609db059382d1c089208930796826b237e30d1b022d44fc6128a08928ef8c374c144915f187d682294154a0e5f0466836b435620bd48e78c374c112514f184f183cb412520893051282c9c26e3041b05fd475c61a360d468ab8c3cb41125197186a38229c2c020dac8b38c3eb416d20e67045b8253c159e1c21074c8346c19751bb1820083fc415020b09079082ca419a11eb186d283b522d631461020946ac630620c868958c2b8416111cb1869582ecc19d518b1820d8391a21630c93044947cc61f5a0a1d068e82b8a26630b8505ec474c628c21fd08a98c2eb41eda04150830824aa2c6304010d0083fc22463040104d085e82286311610671460c61c3609468818c386c15f51fd185d683b8c33a20abd0e6884984082519d185d683b8c19060e83065e84b46146604128e68c2eb41dc60abd08884434608020ff109c882a04112209a10668873841e520b088f28c2eb41dc60cb306d9811cc15660bb30539826ac19d60b2b0d8844e461fe20ba10c70873841611119185d683b8c1be60ff3020582acc17660a7304d5834ac1dd61b118a308104c146612610741844461bfa0f6c8f08c3fc41ffe089f058444846165a04488e08c28b41359141184d6836b420230b2d0466811222fc30aa906d48112227c309db05ed8106c1a360427066385b8622c20ae28d70c3fc434c20ee28e70c2ca415220cd08c70c3ca411c20ad08fb0c3d6c19b6041b068d82c9c1a8e19618b00826b222c30fad069e828f41bd91a6187f182c2224c30a33073e8260a28c3043307fe83a0a20c309b304c547e8617620b408bd0c2e8415011ba1820d8276a27430f6d0ed0c2a0416560a730239446861f5a089907ae82d0417820f988e50c35241b5914a1871e82e6231430cdb065d84c8417e20bc1074c44c8612360cdb05a0825c41be11121822d82f6c1a8e17c08d10c7b0424430d1b0e10c116c17b60d470453858042f830fd105e8826b41b5a0e2907a48112223830445022447b0612360cdb06f882fc412e214c186d882d02318308bb055d8106c1e3609db056d8112414e20df08ca0c2e141ffa04388f20c3eb412360cbb07bd83bec198e0e9907cc83d741bda0e1d04bc829e41b620db9058c82d023d030bdb05e886a061ca204488940c278c17b60e3b02038229c2c020a250722825140892089307f083ac4199a0cc88b00c480413c51a018a0082a0224030d3307998224a28030db305d983fcc1611) (ReplayFast.packedGroup 6 0xdf105f886d2c21160bb1022482d04264209db06b88106c1c8e0dad04d6825d43d151b4b8ea584f3408911d4b84f18276c08360bfb02238391c1b5a09ad058285724144a0acd022983d8c1bea0ef90f454762e1f5a1d0b04f14662e084e190b0c2447a2e1f5a09e3057183d8c1aba0e43076983e8a2117091b066d837c417e204710fd04742e14860e4307b14642e1c4e0d27068d8326c1a8e0edb04d6828a41be1180b8e098104a2017116107cc47fce1f5a09e306de811f41d5e08b304c6847ce26e60b0509f686bce1f76047b020d8386c13b608db07fd81124241a0df089b9c321424e60ed9023d8386c11b609470d39c728417e11273872483d2417e20dad0eb88336a3f670fad04f184acc3fa60a430721822cc131a112107b18346c1c4d12b387d6833b415da08b304c6844841a36091b066d837c417e2132d0bc982e6c14b6041b078d8276c168e140d0224440ce1f9204488fe9c3eb4242611d307b48774e131a16708ae9c2c3417460a0c88e9c6e4c1f0208af04598263438421a850c6186ce41a360a2506ad8336c1ef60efb06f8810a42f2604490ffc833a431ea0db907b8829e41d861bc28bc9c39243ff91b9384598263438421a850d9c8346c144a091b066d837c4265a042905cd8296c08360f1b04ed82d1c2de91d1384f18550c27e21f228889c2f4425ea12188b09c106c1736132c8909c3f1428251c1386be8260a28271ae30586870843d7a0d1b066d8578c3b0a19e28af1c2c141d1d19e38d9c837c412921a63099646b8e131a1c210d428630c36720d1b04a48356c19b60e2706f88698c17a20fc90450843e41ee11a6384f18296c22120f1b0729840a220c70fad05cd8116c08360d1b07f58231c19760b9907cc83ba415d20ded044c82d022947178307414628e1c66114d04c147c8e263a0a2508b28281c1f220f1b08814648e1c360a1a8891c3d341b5a0e4705a38106c1e3609db052d82f441fa20a510b3446f0e13c6089304a2838b4144a09ad06428391c2212041b05e88276c395918c3859382a9c08360c9b05cd8391c087617c08aa1c2c9c114e0aa7020d8346c19360b9b048d810ec215918438723836b220870d2d048183cd22f070bad07718720c08260f6b067582acc17660e6b069584b3412c51c8385d683b8c1dfa0d5307b684bf412c51b038774837b226070b470f0183c6c08a21103852d82f423c070e4705a38106c1e360a5b05e883f441ca215388ffec3524285a0fd08dfec26c4089209db020d87e141c8e193c8f7ec2f8408221d388d7ec6d141dc512fd8894838aa39fb0b27045382a9c08360d1b064d82e6c1236043b0abec2f44205a1a8088bec3d0c14e91e7d85d683b8c1c560f6b0c5e471f61ffe08d10581832d43f7b0bcd056945ef61a9a04748ddec2b94179913bd84d6862c413b515bd84f182c9c1d4e111c8f5ec5ed4125a16988d5ec296c22120f1b05a6840a2317b186907b6442f613c60407045386fb41449133d8c2482fea3a7b0b05089e454f63bda0ee28c9ec2d341b59113d8ae4811241c8a17490d86448f61dc6088b07b5844b2307b189d07d6440f61ed61fdd8d0c83a0a2fbb0fad04f182c1419d21a5d0722825141f0a044904ed82f6c0876041b068d8326c11760cfb07bd8331c154e1da906dc8224c1bda0dc3053c469761f5a0a250fcc82fec080e041b068d82dec118e0cbb074c876a41f320e1906f6836e4353b0e1d053c44a761f5a0cbb066385d62313b0ce90c864427608a215588f8ec2f4425ea1b1d87c882d02263b0e450528828942c1a0bd0888ec2f4c11251e1d84ed810ec08360c9b072382a9c303b100504f144076345a0b05068d84a0237db0a85044944fb619d20cd88ef6c26ac1cd6098305498358a3ddb09ab04c145bb6114e1fd90cb844bb611920a248e76c278c144a08c907428321414b208930f3682ab413a60f71070c82ce23cdb09e3046483a14300a0aac8e36c2ac41681146d875882fc230db09e3078685ed416820ab105f8873d41eb61f6106668106c1c5a1ac48d56c116c17b61b848e56c2944089114ad865082284197110ad85e883f441f220a51089c44cb617a20fd10450837041681112d820983ff42661162d868d868b6160a0ce90f20470b61afa0ee08a16c296c3ab20dac8816c2f441fa2045104f082d02279b0b050e46477361be20bf1023885302239b0bad053a8398c1f4a19288966c26741ed91ccd8200826ac17560fab055982ecc14e60cb306f983e2c13e6118c88a6c3b8c13560bab055982ecc1ed60d6b0f4c4613612320b988826c38ac16560ab305398362c08e612310832466361a320dec88c6c2a04246213d9074a83c8419a11c8d8d448346c19b60df10514810a4361b09ad051283d1c19360e068c86c76a41f321c0d066c45836140e0f1b052d4483608520a248e06c28741bd9140d8514826b2301b0fad05ca82d7414a917f587f58246c08360d1b07ad8391c17b60bf10b7ac54541b591af5858e833f225eb0de107e8473d617e21dc90cb8463d613c609db06ed8106c1c360bfb0723837ec144a09ad06e9835122ceb0feb048d8106c1a360b9b05ed83f441fc204488bdac278c12361699068d838b417b608a70cb887f6408911ab587ad8336c1db6041b068d8326c118e0b2706a38349c3fc91d358b9282a022a6b0d07058383c1c08360d1b078d8231c164e0d47049387f92206b09b5022f47f5619d616448beac3d3c1e7a0fad05b483da41e9e0d990546822ec19760abb020d8346c1e360b2706a3865c4124e111489aac2eb41d3a0a188aaac32cc1b660473055982ecc14e609ab067582cac2c8a1248882ac2eb419e61b250559825f435511d9587d68226c3c2a0c9b049e810f4158e0dec894ac32cc15660e728a4ac3fac1236041b068d83d6c17b6197105f8854561a9204488c8ac36b4222b167904d6478561fd6091b0b4c8106c1a3604270453859e432e11fe587d682a341b5a09ad0b3c85796087a093d06f64479613860dec8f72c3ed414ea0e9306a644b9616560f6c8e72c2eb41dc6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92b04d98372c19ea35c18a7f83bda4b830d7d067b8d404175a0acb05598272c1c560f6d06ce82bd4237d32c185d683b8c133a0d5307b6838ac1a560ab305d982b2c19d61dce97a0c2eb41dc611cf04598e8041eda0e2b0495834ac156609b305d9833cc1b160acb04d5823cc1d160dcb051582fac19d60983074189c044c020ee310c083314168a1dcf077183d4c28c20bfd1f80833d417220cf7077b854c4145a0c950c038335438fa045690c0c3b8c51020d7d020986464196e0953046983d4c1d6e0f79067a836dc323e0ef69440c3b8c19ee1dcf1f80c3b8c1ea60cf508df49c061dc60b0d077b8d40408260d5307a9833d26a0315cf0771494061f5a0cbb06638389c2abe116106f68368c19c5260186a98773a74030a9d05d68497c130609ab06d582eac156609b305d982a2c14960f4b04e5810ac1d960fcb023583e2c31fe0d9d04ce82bd41dee0b0d0a7fc28b4377d18ff84c684efc2cbe177f85d68239414ba0f9d04f283bdc145a1c7f06db82be4168a08f88e3fc2e8c16e20e0d06f887efe130e041b07ad46efe277a1b3e89dfc33dc1caa16bf04f2846fe1dee1e1d0d9f45afe1ffe169f022b844fc3c3a1b3f077b823d43a3e042c8d9fc28b431b20d710738861b40891113f877183ffc146a0e3504c882c441d6e16df06db87b7c1f9a0de304918334c263e0f7906fc8330a3dbf0b23057a45b7e1f0a0e190c508346c1b760d7b0203834e4144a0a590642863042f51155f87d68402c22c2089d05714597e134a0c948d2fc75c41559125f877187ebc343e0e8304d582acc1396042b07b5837ac08261d1f077b82c34393d169f867b8630c2606181c8e4fc3ffc39b20db706c28248c15a6043505e644c7e1ffe17bc8e8fc27941c460af48c8fc2dc41f0a0df10ee4842f2343f0bad07d683b8c15fa0dfd077e83674173a099d075b8104c11d609b307458372c15ea0ef7051682c3428de08f906db83e1417460b7106f883d6c1db6041b064d8231c2b7a0d2706f682b0c1ec5146f85a282be429b20db68fd7c3b8c19260d7d04c982a4c19ee16af07418539c1b5516af857e837f41d6e09e304c687ecc23b60f0904668525432e21cf506d68346c15620e47066d82d0408360df106a8839ec150e0b270a5682a8439e208b48ee7c104c2b9f09930549811d2239f0ee30beb86edc399e16e70bbd4733e1dc60cc505a28101417f20ff906db84a3c1cd6096b06b582dac28760ab304d982ecc1f660f7307b582dcc1de60bab06b983a0c3d4e0dfd077e81184172204130e1682342251f0ee30cbb82a4c14c61cf7020983bf42df60e8304d5836ac17560ab304d982ecc12160a4b07a58272c08560e2b0455837ac1d960973056986bdc1d2a17fb0230839543a2d1af787ff8279437791cf785d683dac11d60ab304d9826ac1b960e8306ce82bd437cd197785d683b8c1cc6099d07e183a0c13560dab0559826cc1ed60ecb089b46ede175a0ee307b6838ac12560d2b0559826cc17660acb04d5839ac1b960ceb074187d9c17f20db70b1b8398c1aa6113782098264c08e91637877182a4c14c6041307a9833d437cd10378bb38378c21cd17d785d68260c13560dab05d582acc13660bb304858292c1e9609cb0215838ac11560f6b06f583b2c12e60f8b06b583db427ce0b45020282fe41ff20db70acb8465c08ae04610fac827941dee0f0d0d104565e192a09e50df34465e175a0ee307ff826941caa1d1706ce83e7413ca0ae5073182f341e861ae88e8bc3b8c1ffe17e707a18298c08260af5077e8397415a6041905e6826441c6917e788e686f9e25b20ef689f3c2eb41dc6046d0bbd8378c314616e785498264c1ac6096b0a73c26cc1d9604748873c6dec17591f678a9e85e0a2ecf107b0abd46d9e19d6041289b3c3fc4175a0fff052e8279435fa0dc905e64699e175a0ee3022c86e9c15260b7d091e829742ff51ba785d68398c1ac6045d05a282f62234f130306d647a9e175a0ee306ce826741dfa0e9502098112c15260fb305b58398a264f1e3b07414749e08020bad07718791c192a09a5023283e941caa0a8107b68388412420d2108e383bf4133a041307a18398a238f0ff1077183ffc1cba1f3b07e18108c082618a306e683d0c198a0b4504628364c1792094d05844791e08020ff105d683b8c1ffe0f15059082a0411820cc10560870641eda0d9d0572827941f3a095506da8258c1daa0fb508be82d141a9a0413020487ef2260f0cb306d982acc176609ab0a034781e24620ba106d987334176614078fea8260a300f130304d64401e196615fb06d945fee1afa09a5064a86aec2df515fb855982ecc13560ceb087d45bee1b160f8b055982ecc1ed60bab087dc59141d051f7b846083b522ef71ce90a5146dee1eda17830fee838aa2af70bad07718104c2a7a0ab30715879f41eda0d630a948498220f70bad07b5833ac15660bb304d5839ac1a56116904c147aee22421dc906f846aee175a0ee306ce83bf4192a1225020947cee08020e8304d582acc19660f4b0540838841c691e3b85d6826542b4a0e94891dc3db41dfa04128a1dc39ac1ad60ab305d9838ac1ed60bab0f6d83a0a2bb70f6d077e83a0a23b7098d0bad47b6e175a0ee305fe827f40826126107b64636e17320ae9065082d022eb719eb06d78355c115e0e8f054782abc1e5e09af065b8259c1a5e09b90cc586a241a36091b066d83f1c1be20bf10e4d826b41c8e041b04ed84a6e3b9a04488e4dc278c1452044904ed810ec08360c9b05fd8391c154e0dad0b3c827742d52092f0df58374c1f0a0893022983d8c1bea1e8a8df5c289421f20bb9098287a2a33d70fad089583894194a0aa506f3825dc1a9e0fef076f83f7c087e0981076b826e433161a89068d8336c19760df10bd58112414520fc904d6851141c8d17ab84ed810ec08360c9b074d83eec17f60e470553836b4135a167904ee85aa414de0b050674828942b920e990488828e411b1112b8cc5850ac1c5e1a890915c346c19761e248a15c762c35120d1b048d8336c1f8e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb99050883b641da20e39072c4bce61ffe08b304ff49ce6175a0fad07718278c1ffe31d904f68244c13fe098d181c83db41c560ab304d58260c1d060d530209835f41f7e1d8b07138662c1a3608cd06a3836b260731d8b02138349c08360c9b07f58276c1db60bf106f888ec41cfe0b231ed4837ba73b30ce90582829e263b30fff15f489fa44db2098d04e749b66175a0fff12b8826341e2e3b9906c6832341a7e087f11ac83db47ee2104d1038810dc1d7e3b5986578284467920fd091acc1004175a0fad07ff82a74133a0f9d189483a0c2df60c95054087334134a0a21021b83afc3dfa0fd105cd8116c08360d1b07f58231c19760b4106f682fa420153b9985d683b8c1ffe35a904f78e864133a0f9d021183f0c1d0616fb043f8104c13560dab05d58223419260ab304d982ecc7fe20d3f06f98282c1616088b05258332c08560e2b0455837ac16960ecb07e583cac195609eb06b5810dc1d2a1d270d33832bc16de0b050e894e866175a0ee304f183ffc1eda0e2b0559826ac1d060d5302098324c195e0b0515d4868b24fd30fff1df4c263412fd2be984f183ffc7dd20b8d07c682b3c12fe0aad06a38346c1c4e3ac89f74c3eb41dc60fff1cd483da408ce09cf05c08bea41f1e35a914288104c1926276906f882b6c1e360abb0f1249da6175a09e31fd483d3c68d20f6d1c88838ac16ea0ab304d583a0c15fa1e25045d8106c1cb60b27075383dc411260429051482f4a68d30bad04ce8c4a41d061ccd0b388255a7f530d150bea4bea63c4a18c1078284b1277530b0506574aea61a3604070453848e27b530a7104b88f6c26b530bf91908496a617d20b409cd4c118c7ce20ee312b88ac241af2285102098324c639221c91d24892a454512ca9868d8246c265924a99ae48c2a459120df09854c328408e2044906a4825247a520d1b065d8331c4653116105cc4f4a613c6040706a38229c144a1cf105564c4a608020bad04ce83e742df60c95076083a5254530fff021b8a0a4153a0b2316788dbc45c92087e9414c3ffc72222071075f832bc142235c919e4811441da133c985cd8418c083608c708b04d72641220ce3051e8b3c4298131c995648872613b60bdb020d8346c084e3ac995248f28255930bad07ff8d9241e2e254907b6838ac156609ab04c1829f412ce3a490d1682c1419d20eb1068d86bcc19b217dd06dd839624a930a9d05918b3c46de209171f24c2fc45c9323b106f84d926651232491d24cb22417e12a49851e8338a6493244906f883d6c08360feb0a604912640920a9d10448b3c44761204985d683db472220e2b05ba82acc13560e83057e8ba2408520a290ade8106c17f60427051282ee41ec52e89822483dc41562095b0c9182d0265132c8905f8888c41be12c8987ad83b6c08360c9b04638349c2861208985d6826741f3a0b230b7d89fc41c7d2b0985d68fdc4153a099d07ce8f2841d0616fb068d8116c17b62cf11b7882fc41be23bf11a0482d0412e20aef047389fc268130f4105588112414e20aef0473873327fe30fff078b834fc4fe31231074a4efc61ffe25f105a082ac45de204490538827ba4be308a10238825c408920f57072483b425de30ab10d444dbc61f5a0f5b076d8106c193608c706938928259e30fad07f58226c08360c9b021382b1c49413f7185d683b8c1eda0e2b049582acc136609ab053583a0c1aa608a292b8c2eb408e6100705398267425c93e7187ff8be4454a20d1b05ed8101c1a8e08a704d389b4417e20df11d2883c5c5b61307185388ba4240e30bad07718a1441646041307b6835f437b20e2a91d8c35c443213db1974882d025b63040116188f2c455620b4107a082ac4150204490803810a4145229d09558c3ffc12e23a5104f74f2c608020bad07718278c1ffe285102098324c11263e3107b68267416461007054083d041682047106b88112410fe0d4904a4877c415593e31820082cac14e60473054083d041682223182388f0c61d6204489618c288416820ab10224829c41ce20429051482eb453a20e8304d582acc1c560f6d054e8e74450a20e2307774e74640a20ee294e8c3b8c13c60afd06a982f4c216204129368c3b6c4ea20c9b021e8349c19c53cd184f182fc41be20bb105588112408520a29051282ab46ea30e53056649d461f5a0f5b076d8106c193608c70693837b4127a0ce29ca8c2eb41ed60ceb055982ecc13560d2b096683a0a74a31ab514d04a9461f5a0feb044d8106c1936042705638579419c5285186918248c7221205182098324c6d212f9187138f284087a0ce29dc8c2c9c114e0aa7020d8346c19360f5b048d810ec17e20df110c8c2d041ce22e918558811226d230fad04f183cf441220ce30471824cc112608a7068d8331c253a089d06f648246084e092706938106c1e360c9b07f58231c15760edb05a08402c17820bf09c88c2eb41dc60f6d1b08838ac1aa61fdc9b08c2eb41eda0f230f8c824aa64230a2318f0488461922089105014b04608020ff107ff828c41c620931069882424166e0df707fb8383c1e1e0a010700828241c122f4107bb83a34116621e098f0c40dc1dc521e185d68f4841d0609ab055982a2c1396042b071583db4153a3ea110b08d704175a0ee3057a833d411ca0a5d07668334c135a1f61057c8351c17e20db7068d82c1c26420fc105ca485861ffe1d950a9a8c984085a30a1067a83bda64c32c61057a8ee841ded2c61847283f9450c20ef69c30c346c351128618a9a86ad4172a0df105f883f041ae20b409dd0c54d4356a35a106f882fd41e7a04549ad0cf284356a0d1b14d0c2fc432e20d490d444fa86175a0bc307ce8d70411ea0ecd1e50875c413593ca187d68331c1c4e24a186f68338c1c3a0f629850c3eb4142a0a2d05ca81154135a091d0723837b44643041b04634f486175a362104c1826ac156609cb071583db41b3a099d18104d886175a32c117e08808411d60ceb04d982ecc1b960d2b07b68367460430af51ae0480861dc625c102094bf06175a0ee3077e83d4c1eda) (ReplayFast.packedGroup 6 0x2ac515a28b0947e8a0df1068d81124148e0d4702388b432659b0bad07718362c1f1616fb055982ecc1c560f6b05d58260c12fa0d7d091d49d361dca0ae509d04ad3615ca0f6c99a6cc1346792368d0528839141da22e4d068d832ec429b0cc714468e6325c9b0d3b06bd8101c114e308d051283fac11360f59020d8326c11760ac708054c1366792368d0224832141fc20ed107c88e6341a360dbb053d8101c144a34450ac24e63612360cbb066382d0415d2100a9746c393415a9368d87d68276c17b6041b068d822ec198e1161080582e641dd2198c9446c45843099308d9d0682514144a0c85022482944165a0d2907688dad416b210689686cf3441681350d87ff82984174e046706738379c1a2e0f17064b8365c48193a0d84f18224c217a0a8507228d1d40891340d8d2f8db12481b0fa904c6822cc6d8a3f451c304ffd62c020b2704538106c1a360d0719fac4a741f5a2d95059e8327414a925f586be8b4d4082529f5867983bcc13e61b25055982ecc14e60e2b07c583eac264d22f5844d8326c158e11610f0a493d639fa16009c7acf254135928f5844382a1c1aaa0f349fbac26b41a5a0b2d15da8112276eb0a2d04d68391c1a8e041b068d82c9c1c4e397586718b9d415c53175868d8351c114e181c973ac3eb413c60aa304d18b79254eb0ded06518224a44eb12211b624f1d66d8a0d1b08904d1d61fc22b85076882ba436393075877182ff41ea60d9105e44ded612320d1912f24eed6206a0ad695dac5bb413c533b58bc986ce2476b042706938106c19360feb04ed83b6c7c9131b587d6832ec198e1b03074c4dad667920de107684ead667920ed0955ac37cc586a0ab304be87bb2596b09e304ed810ec08360c9b021382a9c4b4a0f62979ac346c7fa9373584ed82f6c08360d1b045d8109c198e3144969ac27cc20aa0a73077e83eac1d05313587c28c994144a0df10ee48101a4c6b040105d6839a412d2123c911acad1467aa0df0961ac2eb41be60ff3055982ecc13560d2b0aed4ff5613c60bdb06a38229c08921fd905564cf5614e21fc912804f7564baa09b90fe98115a4bab08b31a2a88a545daa31550b228b0425dab09a505d68b0447e8a2b450519859141be20f6b0475833ac156609b305d982b2c17960e8b06e5834ac263e0f6d06a185dfc27c204490538839c41b6e1edf077b4c556175a0f6b0475833ac156609b305d98362c1d160d2b064a85dfc1ed93455994a8bb1417b60d470453865c4135a0a4d1e4a833dc12fa0e6507da82b2c2b8a0eca96cac3eb412360cbb05838331c1bda180d071e81154122a0edd05a0810841b313295964a88a566a2a0f769e4acf05413c52c95855a826d419ee04571fa28b392612b0449023882d027e2b091505a04bc5617e20df104d88a592762b3be505714ac561dc60fff057a823d416a6042c9a8ac6ad42a6a321505f8837c41a360bdb06a3865c4135a3a1586a4828a40891321586638389c70293c15846683d342ae20448920ac584c13b5381587d68ef945f220ae3022a8295419ba0f1d06f64ef962bca0fac95f2c3eb413c60da307518b7961bda0ac30449497964b520dec9cf2c3eb413d20de910f2ce7141bd93ee58d448346c12360cdb18c282894391a133c9172c275c156a0dd69672c6a243d761b3909148b2a251cb1c210d9c87aec1a36091b066d84cb433c60b9b0e468612246cb0fad065d8331c253a2aa50d814e5961fd20e5c94b2c2ec421160b41022482a8413b60b95020d839d430853265853883e142fd13c65872282cb4144a0aad1c32cdd4413c5286584a482324169227a49fd2c3eb4143a0b1d07cc49e9617e208db066d8386c1a360a3b06a3879b4199125a587618224a734b0ee3020986464207921a592c283b8a7d4b0b271dc88106c1ae20f5b06f84aa961a3214a09952c231c198e0ac7020d8346c19360f5b05ed8226c7c9120a5969289494724a2925159285aa46a492b2586868245a664b155505d648c96168220911a624b4961a1a0a7e9a92c343412dd252586868347a724b0d0d063f4a4961a1a0bd69892c3ddc1a1a0ef69f12c89e41be12e2587d6835141e720add0a184a8961f5a0da3067183d7413f12c2587f58226c08360c9b045d8109c4189202584f183ac417e20f5b046d8106c1c360b7b059382bec1b7208930761839e2738b0b1b055d82d0411320b989f62c3d6c28d92ec5868d8db1619760cc71ba24eb16144a2ac585fd8101c08360d1b04638bd12698b0feb044d8106c193608bb1062c2b1c62893f4587588ed125e8b0cbb1ba2c389c62892745845083b42768b0bf115a2c3d6c15b60edb020d83c6c193608c7055d8349c628b0fad08b08557c19c60b99056e837b2748b0fad04f18340c1db208d9052986bd2688b0939072c49116264e09829c22c260c1daa151906d5481161ffe0ab904dc82dbc215a04369dc2c235413052b85822d829ec080e0ed1046c824e414492585874188414213209aa98c2c4a6c13c609db021d8106c19360e470553826b41b5a0d2d0a844b216167a19589a42c278c1eb6044707238109c17e20aad138283d8a6e0b0453056649c1608a6097505664ac16165a09ad07238351c08360d1b05438336c1e6a0fc906f8484161d060ad30922826aa6c0b0fad04f183ffc1786395112fc836f408fa0b13057f82634116635f9075789fe41a360a7b09f649fe619b60e2705f883d8c1d620fb90d79833626bf30b050757497e64e720fc5179c8fbe263f30bf11d3c837c27df30fff12b88cbe41166097e9d7cc37c43f7e040c997cc3ffc59f208b304e74b3e658f223790b0082c9c114e0aa7020d8346c19360f5b048d810ec56f30bf10ee68f0c246f309e30599824cc11260b2704538106c1a360f5b045d8246c198e2a7906f84e9e660e21320953cc3ffc195e227988058458431b52c7985d68278c1ffe0463045983c5c1b1a0b33049982d8c191a0d3f0449821fc46b20b27065383db47ee2041b078d838ac209a207105cd822ec1f760bbb0559810dc1d7e09ab04c1829f4195e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf270c0e488ce1f5238330bea8d45477a60e169c19c25041a820b310798826241a1e0c8f0d5a83bc277a7317514e94af4e1e7a0d9499e9c47cc1d5d23d38723826b27ba7041b070d83fac13b608db15bc4a74e160e321498e9c278c1666093304494bb4e7e2a0dec9b69c2f6c1a8e08a71c7a865c265a70ee306a582d2c156609b307b5836ac2d6128d399da8a39261a7098d1ba94834e46a63f53868d82c1c67e9375395a289d4e6e6a2c2515bc4ad4e15c22e8c99a9c431413c5235386a3845645aa72bb50d444d54e1f52351492a9c264408060e3494a9c10041fe20cd105688338415c21d349329c3fc439c212b105684c94e1a36225385ed889b278a7040105d683ffc57c60e25049283494164a0f2505f3839dc1aee0b4f05f78107c16be08df056f82f7c1a02099506c582e2c1f160ab304d982ecc1ee60df304e583dac16960ef305d5859146e260ab904dc811bc1e5e0ad70234840726e270ee30fac85bec1afa0afd02098254c17fa146107a98354c1eea095f05168d04c15ae13d9066882e44159208b3058683ea45e6a36c49a09c11a42fb228f5020d82e6c1c8e0dd107b082b54149a0f0d06564af8e08020bad07ff8870c14d20e6906b48299c1a6e0f3702278293c1a9e0ccf07678373c085e090105368bf0c1cae09b9045988e8c41460cc505a283fc41f52098d1b628346c17b6040705238351c114e232d07f58226c08360c9b021382b1c134a116104ca84c6419c60ae306c583e2c1afa0bc315f282acc17662635021a82e3c1ee60a8b077982be419a20ec905c848e8e1fe204330762859141ed608eb077582acc13660a7306798362c13560eab020582b4419a2099505708335416120c83074887384140520a3877183ea4131a36c5068d82f6c080e0a4706a38229c465a0feb044d8106c1936042705638269422c20995098c8338c15c60d8b0b7d835f417862be5055982e3c15160f6b05bc8234c08252fc3823489374678527c387d68dc74433a0b4099e1cb70c157231c304c74b70e6386098f146e898d41afa1c4498e1cdb74151d21c387ff8a1f415fe09ff044b83fdc081e09cf044f8327c19be097f1ad6810dc5c86097d06d2826541b160b8b0559826cc14960f6b05a5859145dba0ab905b7832bc1752357d0f588254469f92e4399418c10c13520ca902248276c17b60fdb020d8346c1e3608bb06638c3b260872c831a818ce0c71fa32cd05598265413563b8499c1c3ffc15720b6f06578da3455060d8b0559837cc12a23ab507f08112415920e4d0f084aa0e51ba20fc9941c10cc14660ac51f3e4b20e51060d8b05598292c6af9288385d6826541d2a242d107e83d5412aa0ab30725826ac176608830695866926a070fff127e82ae416de0caf05d48278c6806093305998224c164e08a7020d8346c1176214c9a01c1004175a0ee307ff8c37415660cb30715822ac1ed60f6d107e82e2c13660b4b04a88d3f413aa0ad506be83c0c174a04131cbe82a0412a60a2112be8e63413de0d1b07c2842f269fb0f611d5a493f651ba38fd87b585914659a20fd84ca83a54174a397c9bbec106c1a360e4705ed8fdd266fb33c9088982f441ca216749abec10d412a9257d84918e59272fb040105d6832cc1c563dac9f3ec1004175a0ee302098bf341ed60ceb055982ecc1b160d2b04ca88eb41d29287d877189b74140a0ae705db811dc1c9e0fef078f82a7c1b3e0be310ee826e4175a333d0236825f41b4a0fa9155e848c4547a1bd906594aaf608022edd04ca83b141b160f8b055982ecc19660aab077982eac15a20cd106418338444220a80999ec2eb41f52323d0918832cc08e60ab305398362c13560b2b07b68a8f41d060d9d0b2f4a8f61fa62dcc991ec34bc4aba0bad07d6826346d8a0d1b05ed8101c148e0d47119683fac1136041b064d8109c158e09a508b08265415c60d8b0559838ac565921dd846b811a468392edd86d285c626dbb08b319a649b7641ba043107d382cdc1f6e0977070783c3c52b924dd8b2283dac51bb0ab3186ec362c745920dd9ad68b7b476b92f5d820083254533a38449daecc57414ae0a37049b8369c1dae095714ae495762c02162d04534a5761f52341c98aec11a4593a094106a082cc41e620e8906878323c1d020889067883d6c11b60cdb056d8106c1c360d1b078d83aec118e099b023d8116c15760bd107e8825441a220e59178e4a67611820b2117b64867612320f9118da82e6412ba0cb89d4ec6ce42f261abd05e88394437f92c9d9d8e83f9c1ebe09df021f87f4a613b09ab04aa82acc14952f1d8582860f26e3b0ae906f082762763b0fad17f68d4741ed20fcf07178774a6a3b09e3188e8d074162612b2988ec278c122608b304c68762c084e0d27020d8326c1fd609db076d8ade2683b08b304c68db14558a37351612891b46e592fed85208398412c20e9707cb822cc131a37ac9ef6cded41f592ded84f183814120a0ee7053b8253c143e099f07cf8335c08d208b3051282fec080e0a07020d8346c1e3608c7065d8c3b622c239e508054fdb676da0b2e97b6c100408c2129505404edb612a20bd105cd83e6c08360e1b07f5839ec08f60d391b368246416813e6d86818fe9419f9366d85748378411b13a6d882c82e6a54db1fb3076b4c9b6558a3c6c9136c351c7ee93c6d84f183814120a0a249236c278c171a0f8d056783d7c16fe08ff1a064deb61da21bf11b624eeb6568a0ef095d6c2a8c1c5a0ff491d6c2e947b5b0f6d05f282a026b5b040104dc8bf3424622aad1966894b4132a0e9505d28eab61e420a809556c3b142c8a0f6b077582acc14e60cf306c58102c15a20e950570833843761372d868d8291c1a8e232c9596c3db4153a11e49196cd0b47e8a0df11e688c2524a5b2a2d09ec837cc1fe60ab305d98362c13560d2b12224e8b6134a09949516ca7d419a1322d8200826541d2a0a650bc24d0b6131a2b449216c1004175a0995074a83694174a274c97e6c4c1c1afa0ee306d98cc94200e0bb3077e86d9a5b9b098d1ae6cdb146e6a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3125158a82c543dc934c798c3862941c560d2b059582acc17660a73067983fcc08e62b4789188af6a668f34cb051b48d1e69960cd69ea3cd32c126d2d4797c38f11c17e22a4707f58246c08360d1b05cd82f6c17a2328707e84a91e265a0b9b020d8b6ca788f0f5b066d8106c1a36045b05e883f445f160fc90a9c4be1e1be20f5b066d8106c1a360feb1b2548e1e1c4e0d270cc58346c19360d47076d869ca630f31fb17e6848c27d0f0bdb02038291c1a8e3c6502244aa1e11662c869943c392420652287857483ba443c92c879b6d8caec4f7620871443cdeec610f122b1c1d4821e1f5a08a5065282a9412ee0fef076f83b5c137225fb072f8b8cc3c3a22b315398346c1c8e094705838106c1c360b27064389fec580e32b3052f4b01e6ef629f512968ecec1622257b059a84f6415fa16fb1fdd49fee63b612310f038401c14fa0afd06ea8f254126925fb9ad68297c67b60b9498fdcbf3479f60ec50b2283dac1dd60ab30539833cc081629529e7dc3b8c4a7613d906f98102c556a0ab30539826ac1dd6180a9bbdc3b142c8a0f6b067582acc17660db306798362c7f75257b820082eb41be60bf307f98102c156609b305d9829cc1b1609ab04c5834ac1dd60e95139d87d941d060d9d0790810527f7709951f9d83a526f772ec51c1d49eee44a60d1b048d8336c19760b0718dd83b5c12ae3515155d88b9263770eb504da8baea7d772bd3052f4baee63b61e251a8a828fc55772bb315bc4caee145e0fdf105d8b2ee177e34bb8f0e88acc45ea0d1b066d8ade241770b551ae64fcee08020ad11ded833424e7731f305d64ecee196604730559829cc1b1609ab0595891124a770ee317e68c8ec15660cf304d58a54c1306040b155a835f42ad1323b86f983dac5bb53c3b86638389c7629343b82298cd4a48773f531c1dc101c1a8e197104d68278c5aa61a8906e984bb277b709c11d564af6e27b2295299edcc94c160d23db86638389c2dc12ddb87718a54c4bea1b249cedc270c1d862a7498edc3eb4114a0ca505ca8297a6db70f5114ad8cb6c45b52adb8d3182f4265b7122b0e1048b6e1f5a234b04528329449b71985052f4e36e14aa045517ad81084193a2ed297adced6c13320ea105a04ed6e1f5a255b052a8115413320b651aadc3b741bd9255b964283eb272b73f530e104a56e1ffe3c5b06c182e5c111e0a2f05cf83f7c1efe0bff13cd83bfa78b70fff15cd822f4152e090f05e783a7c1dbe0d7f06ff833fc4f37046904598cd2a57370fff1a6582bfc13fe0f17044b83fdc081e09cf044f8327c19be097f14358b1ac1ffe0a99184d8beac13b60bdb020d8346c11760cc719b54c26e7e360fff1dac4fc6e175a0fff075f8e9cc156a2fcd0934810d46ad609a5187582614195e2ceb05b78806c659a22eb064a835f412fa36051cd286464434a146104d582acc08560e2b09b383db24037040105198591465a60f6b0475833ac15d60ab304d982ecc1f660d8b0645834ac1e16094b064a8116412aa0b210a0c8bdb412fa1f7a9175cbd74613a09829675cf1cc12a2094511958346c585530eb87ff8289417f60407020d8346c118e0cbb19b5c8ca420160caf193583eb26ad70fad07ff8c74c164e08a7020d8346c11760cc711948402c195e326b9cc683ba411320dec9635c3ffc7751346b865d8331c6795386b98e98289250d70fff055c82dbc4f560cae97d5c26a41952044893d5c8eac13520ca91b4681122475735ab050882544756935ab84a883eb466560dc507e28e72c1fd60a1b058d8226c08360e1b078d8326c173608bb067d825ec11f60ac707688ecac1c320d1906dc8f12c1bd93b2b869c835641d31332b991588cae1fd60a1b048d8106c1c360d1b05cd82fec12f60bdb076883f8408920e4513e5842f26457382b04a2858b45857045b05ed8229c7419382b8d168346c08b60d7b0203842f41da227cb85128240c16b208b899e5c2e647bda0f989ee5c246c2cea0d1b078486ab2739709e30f8e82e6c1f36045b020d8386c1a360e7b023d8271c197627c305c98f9b26997046911258a92c6a1a3173072f83efc119e091f06df82afc1c2e3e4a99a5c263446973f450f5d86ce438423ee5068d810a41236241502244f92e1166098d113a4d92e08b60bdb0abe4e92e1f0a10449525c2e9c62e60af69125c2d546f153c4b960583eb258970fad065282a947de5384b8520839041cc2096119c5837425f1708a105e84de2e4d163a0b059883cc451e5338b85cd8116c14b6041b068d83c6c118e0b27071382d1c22c219149745c3bc46d660cda9345c29041c820e6104b08358416c20b8907c483a5c1f2e0dd105cd83e6c08360e1b05438231c164e047b06438359c1f5a09e31f058224c6c160ded06968380c1e693e0b87a6823f41fa9360b87be83ba415b13a0b9e0582b3c1ebe08b31bb94f02e1166380a9605c37a4353a0f989205c32841931380b99f9826341f5a3bf3065282a9413be043f1f794efce65e60fcf1c794cfce13c60e0504828253c143e099f07cf82634758931f3874a8c8b456993ef39b398aecc5c660449072882cb41a6932f388d38c1cc300e08cd05cd82cb4309138f3871789eca51e70cf1066d8346c08b6267307e84ddce13c60b8d07c683ab41c8e0b47020d83c6c1fd60a5b05e8842741fa13173855a8a1f242e70f1906f64f9ce2c023a6d06e84d9ce082215f09339c2844156d3a73855a8f14a54e70dad0f0e88cca44e70d1b1e39c246c19760cc70805845847bda0b989839c3f4417a204510f7e4bece161a1c109bd9c2d3466a527b387d683da42ce12bb3821d8787419360aa70b004b6ce13b62b789ad9c346c46c925b384f182f6c1a8e17e105c683e3411592eb387d4837c26d670d1b1359c351c114e16010c0e4cace79660e5e9159c229c61653cb385ca8341c160e041b068d82c9c616716011b69482ce1f5a09e31e99836f408fa0e97068783ea467a523338808826b27a670fad111982294194a0fe705bb8397c1f5211851b694b8ce150e0e87020d8386c1c8e) (ReplayFast.packedGroup 6 0xe5e9cefcfd7c550e3edf175b8e0ea7dbf2adf1117846941cbe3c2f05374ab7e1dae2253068d87aec36720d0d05c383f1c2f260d5f1c378a4ba7ebf09dd1c1d8346c160e0d95052f862941c560d2b059582acc17660a73067983fcc08e6305f072f8e97c58960ed69d2fc48c427b20cd1056882c4457662e3307b0834d42be21210982fc88bc54d9205f86ec8f67a7f3f0fad1ced8278a6f3f0dd914e749e7e1c9e0fef1ba94ae7e153229ce99cfc834c117d239f905b846a27b3f0bad174f839b412da0bcf076f837fc6aa631ef059f4ba7e1f5a09e3128f881bc610e0fad1cab83894114a0ca505528379c12ee0d4f076b8f47c14be09b511178397c5c661e1d12178a9ca7a3f0f3d07ca8a55c160d251f87a88f87c14d20d4f02178a34a7c3f286f1d0f83894169e28d29d0fc9ecc43de0fad04f18a34c194a0ea507c08397c224636d30c6188e1c3d761b391b3984424745e0893068d82f441ab60b8705288aeb43af20f7098f7c2a645d9d21ef85aa8d7341f5a08a5065283a941f0208ed1d4e8936c7ede0d5f06868a56c13ba27af07848a9ba7edf25af12b788dbc4f5e313504ee8fcbc6db5236f9f628106c130e386f1012495be62de2865082c8fb1262df09e31f438346c19b60df107388221424b12a6f99298356c19b60cbb06f882e641c320f709c37c2dc42ba5286f87d68278c40df0eed04f68bebe14860943181b49ebe7d0e0d1b066d832ec1c4e0bf107cc83ee415c525af84a282a8c1c5a2bad1d7c8261c1b0e0b8707c3839c408360e1b068d82a6c17f60e471a42826ec1e4e0d7b05ad873b27e5f090d1c1d8346c1ab60b8707e387aec36721793149783dc4263a0a51156d4a4be575a0e7102248276c596a041b1c3b88f4a745f09e30c6186a143211222f84dc8d31a785f2a7315d98b8cc485f0e4704a38106c1c360b270643822bc13c623cf04818224c1e9a3f3691e7c2cd4126a0b511e4a811241c220bd494e7cbb3c138a0bc511398c7da5d9f334f1567822cc441d3acf90538b492559f0fff078b83fdc086e09b904da8ba9c1d7e3f4f18e9889cc114d3f4f91398101c58d60a2507ff89bdc195d334f87ff83d4478e60d1b022d82f6c080e08a718e98e23c19fe0eff078b83fdc1dc609e307ff8b1ac144a098507c2825141c8a09ef04498112419260a49154782434191a295b043f8629412560d2b04d982ecc11e60e0b068583a2c1b960beb07f9833ac511e1e109547cad14414e0bf106f88ba241c9227449247c37044649388f84c68894a511f04130b2283ec41a4609cd056983bd41bca1355183a8331419f13d0f87ff829a414ce0f3705278353c199e0ecf06e7810bc1166320e9307c263478e93a0f911a825c438d9320f87d48883e131a37ba9e07cb51c126d2c0f84c68aa1a681f0fad02138249c08360f1b046382aec516e0f989bfbccdf4195d27f787ff88ddc086e16a904da82dbc5d4e0ebf065782c144dee2f7698fbc2f6c080e08a718e98bb5c144926f784f183914128a0ce91e39893dc1a3608fd0aa2493de6d1a3c7302248346c1c220a7b04ec4bdde6d1a3c73176b8346c080e08a71c3548dde1ea2295b048682ea462ee20a71f528c74a62ef0fff0686821fa7cef0c9b05638956a6cef0fad12ad8295408aa0b9904b28d56a78ef0e05048283ea448ef08b31d624e1de1bea0fa2943bc32b4084a08ac903bc975c1f5a0b07066384a744ab60ee9086c81152476f0fc5079985804164e041b045d83eec1d8e3e6d076c4fade6b660bda975bc346c160e31da935bc2d5412220ab7136b8396463ad3cb792ad8e8dc253934b794ad83b5a496f0d1b022d85a12516f0de910b982e62416f04691cad4fcde11fa0dd4979bc3eb4115a0e4704a38351c08360e1b068d82a1c118e0c8707138458415c60ce30f14837b43e620f1d06ea4e8de450e0fac951bc22cc1ec6042707138106c1a3609db06a3896cc2821303786d78e76419f63dd3057d4df5e560a137302244ef5e1fd6089b020d8326c11760ac7136b4d75e7fea243a92ebc346c14f60dc718ebccd4c32e20a851d224bb5e11520ea9022449b5e1f5a2aa50d8183e6265af375318e982c9c1e4e08a705538106c1c360d1b064d83d6c11760b3b048d8331c08760df105f88c7e45aaf3c73119484684481539579a1689d4a52af0d1b1c1d4c55e74ae0d83078782f7c1bfe11a506774e95e1ffe2c5705af8237c116630d2962bc915c11663f96922bc3ffc19fe0eff07fb8469416dd3f97820083fc41ffe2e170518838c412620d3106fb83fdc141e0b0f05048fa5c7baa20a718924fa5e13ba18a519e3838ac12560d2b189282acc13660bb3056582f2c11960dcb05158392c7c2e09a5053a8350c15c6042704938349c08360f1b064d832dc1fd608c7055d83b6c7c493e1793e38b71a5c2f040105d683b8c754e09dd19938bc9c678e3fc71ab3832f4157a0ebd04de8e4941ede09a51a73848c45dce0ab306f98ad1c15e60ef304d982ecc16960f8b076a82a5419c218649773c33cc1b160d4b0e7082a541daa2b5306f2833842c6134e787f8832cc1d660db30559826cc17660d4b04d58322c1fe62b530e7282c241e8a0a9107ec4d59e1fe20bad07718d31c17060f830221823bc5a4a09a511d3832cc1d660db30559826cc17660cf305658372c1fe60bb509ec839344ca61ae1044a82bd413920f7491d3ce69c21a20df3055982b2c434d39a78579826cc1d9621a7853a832c476892ea787ff833fc1dfe34c69d53c3ffc694e28a7067f83bfc25520b6e9a53c35fc1efe12a906b74a29e550e20a51053ccf1c654a11609793c3ffc5a4e0cff077f87a9416dd332786bf83dfc3d4a0d6e9693cf89c6c4e0473053982cac314a0f7f165d4f89e1afe34bb04df4d89e504e34bb073782efc314a0e2b069582acc17660cf307f984342504f09e305c683e3468193fc784b7829fc18fe1ea493e3c2eb41dc60ebd072a4cf1e7d4a32a511da8e5d25b8f0ef7075b8a71c19ca255294e3c10041fe20ee307ff828c41c620d310504838241dee))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe0504828293c083e0a1f064f83e7ca622046904598243475896e9187ff99a4413fe0f17244859a4608d24a9107128353c087e7890a548df244085e0bdf298882434781d7c9184c694982b923040107ff8220419020fb707fb83c3cf1235311045982434c701489187678237c19be5860b048c23fcd622093ebf88dac44f0c15f1185cd9310420c54f11a38883f9c16ee043f313051c4698c20b17047f9ac461ffe0bf738f05cc46546e0fbea988c3ffca0220d1522089c44416620f3104c483624081e0d0f06478a92cd2230fa904c68ba2ae2230fff270883edc1bee0ff7070783c3cd6c14e1187ff9de0494220aff04ff8327c19be097f163f528461f5a09e325708f51c14860e4304898344c136a222f07df82634546d4411820083ffc16020ba7078b8365c89c1501187d68278c1ffe77812f709ef841dda0e1304899318413fd47e187ff8dfdaf7c30fad04f183ffcabc20ced058983c4c1a1e0aff045982a3441660b553e30557861ffe51e134f08337c151a4540b4f0d11841ffe71e1a130825faa3c30fff06a08362498c2040eaf70c3ffc1a7e0a5f079f824fc11ee0cbf32705eb8608820f89074b9858295c344e1052f83cfc1c3e093f07a78105cc9c209b904eb811a4581d64e184c69b50289c334cb2fb094584468e095719a383f5cb2c20ab915cf846a2bec309b904da8d434445e778139b08287c1ebe09df35b0c26341f522a86b9b0c278cfac20b13078997e02fac309e334b096584171a0f8d022682afc1166098d179b56586131a7240b4b0c22cc131a0fa9193654586696e0a5eb0b0c3ffc14820e410730825841712089705cb83e5c131a724104dc8369c08d23e731c255498611666380b130c3a348a81426187469ed02f8c34da107d493e82d8c308f72630c2a34ed417461864f8337c12fe5860a230c3454f0c30d8d3b505618658fe0d8d3830521861166246cb830c3ffc15fe09ff064f825fc58fe0d1531d053e861f5a09e339d0836f4177a0fbd023e8284c8b420f3eb9d0ded04ed420cbeb1d0c3ffc15fe09ff04bf98a841a7d4da187ff8327c133e0f9f3da05168611660eaf09b98ac146fae17f504ed82f6c08360d1b07ad8341c5e2a7540bb50c3eb413c60fff31508290c12860d1307cb8323cdf0209feb150c3ffce9420b97044782e7ca9820efeba50c3ffca2420ab904dc95c84112e040f064f810dc195e0b6f32608346c08b60bdb17d58f72c40895721a9908398412c20f6706b38369c13a235b3022d54c86ca425d2102348295ce8815d219aeb826dc156e0a57125b88d92ca4309e30702824141a0a0a77066b9c1041f5d512187ff918841cc20d6105c48225c1f52642106b388edc40ed462187ff92884081e0c9f346052886f6820b310798826241d020889341082bdc49fe0f5b20c082b6ac84336b3065d82c1c198e3676b410c2d541f525fc10b0082c9c08360f5b127f57f06db820af107ad8236c19b60adb020d8386c1a360f1b075d8231c1336047b04e382aec4ab626b6b6e0d2b04a3820d1b06638956c1f5a0907058384a7414aa0c9d07b25470613c60d9b022d836ec14f60a470cb88cd4c1fa21685072c8e19414a613ed068852b064afe0fad065d82c1c198e255b022a8295417320d651aad55306a48235d6b260c246c198e5d40bc60c226c7cee3bd6b460c3ffc195e32d7176b82f6c1fb60d1b078d8331c796d4f41848d83cec19760cc716ab51d06551e0448bda0db504127e784107238351c08360d1b07f58231cba83255b28205b50613c63c7739205d506088e0e470566836b28a830fff050f83d7c19be0fa918ed8341c160e0f07020d8346c1e3609db05938351c32e20adb0b00826b45d663a1505f85c90611667d80a920cfd4c9081624185ed8346c12360cc712ad8d1aa9883232112ad5d10608d217e111cf8fadc1aad784184f182e341f1a2876a420c10944b65704182348fdb2a0830fad065d82c1c198e38daafc0c3ea43fe56f8187d48c0da9f030fa916df5de061ffe0e67045b8253c159e09cf07e7838bc1166098d21c058e0608d22dbea1c0c3ea4610d7d81b70098c0414c20e6104b08358416c20fa7053382b9c17ce0a97064482a241f527680a0c0c106c1e3608c7055d83c1c6ced7681ba408285c356a1535079e9500413c620b305aa82fc4642a0a55068d835d4148e37050cb85d2061f5a09b508d2888bc1ece0e1727008b8cc4d6628ff08218346c1e4e0cc707e38389c1c36116104bd837ec19c63b751d2583e8c46fe08dd171258c068a02238736808a5fc22c16d019b628346c1a8e08a7088a865c28a0317e112d9810ec1a360c9b06638389c154e13e108b08fe7c19c56e0187d4970029c0356013e0091802ac030a973300c3ea448fd4601911784f8447b60d1b06a38229c69fe0e1707d486072f8030fa7197f570065b7e384b06d35300616620f311dd655006c00208b1047b83cf415c60a27070d82bec73b20ab6b000ccbfc1b020a89050b83cf478760ae3068d8109c124e0d2706a38106c1e360c9b072d83c1c1db60fa906f8826b408aa09f51a0783dc265ff13e11a7f48bfe1f52279e9e7fc2cc41e620ef09a7fc5f845b7d24ff859883cc413e128ff84f18b8cc303a104304a38224c1c36045307c98321c1fa9237f87d68410c1a720add07d1495fe1a3637b30cb84a5fe118e377d0663485fe1eb60cdb020d8346c164e04071c354a9fe08763735064d82a9c63a52c7f87ff89fdc1a7d247f85d68b6fc1ada0b6d04cb8983c1c6e339f068a826d4477e379f18ab48efe1fba3acf15434b6fe7a1e24bf07128279c169e0bef155f82ae41372046f07978db7415ad2abf946982b5c4876045f1dda8817c74ad24bf9e1f82ae413723d3f1d9f8393c11ae0baf1b6e834ba767f233f1ecf8363c4c1d233f84ab8883a7a7f0fad0452832941bce097707f783b7c14de08af076b8936c547e0ab5182f4a8fe1cbe1e890af8874f2787f0fad13cf8a21c114a0ca5055283a941bce0977076f823b473be383b068d82c1c7d7609b5055a83b5c5896) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x29cf02349b5c41eed6bf187ff957c4140a0ae7023b83c7c113e0a9f06cf822cc131a22feaaf8d95c4ef020fff34f882634112d69f187ff947c4131a040ea8f8c3ffc77d20fff37788263419bd6ef185d683ffceae27cf106b68360c173e0eff231882ae41d7208ef14e782a34117d7cf187ff8263419fe09ff078b8327c11be0fff054c9adc41a7e0fff3f8882ae41372777105b7832bc086e5f110b425ddc61ffe0ab904dc82dbc086e624117d55adc61ffe379f05b782ae4e0625db1021b82ea48fc16d71af889e3043e39757187ff8263415fd657184f183ffc9a626171058983c4c1d2e0d0f32e8585c61ffe6e7104bf83ea490c16e71bbc083ffcd4e20d4102078323c1f5208b326005a9c61ffe75b1067f83bfc13fe0897064f8237c19be73b1021b82ea454fe7fb106e283f1442fe31f705f8837c41a363a7927a05fec66d8a2c2515a28346c17e20df1022d8e83c8e820fc902388923c6f5973b184dc9c0c4fb620fdd31d05f6c6c7425db184da87a94539e2456bad8dd2c4856269b105ef82b5c13724630b4d8c3eb413c67ab107768360c14860e430689837fc126e09b939d0826d4445e7310bd58d18c4157209b9071b83b5c19ae0fa9369850ac61c820b9707cb8369c13725630ba58c3d4408d270b107208398412c20f9704598deb2e1630a992f988287c1fbe043f293057cc6ec624731020f8377c17be24f531c051cc613c67b9107d68278c5f5e4631055c974c411de29cf045f574c649ea3b3eb698c22cc767d4d31820083ffc1e020a6105d38119c19ce0de7068b83c5c192e0d97231882ae416ce763115cf8105aec630d153b50558c698620b893920518c613c6423105c683e341ebe08b307d482634681942319e87930c4173e0fdf3418530c6a8620a1f34b0550c6b06208b304c683ea4497d5831871296582d06308b304c699802e0630fff3d7097544fba20431059883cc413120d8905d383cdc081e0d0f06478295c972208f704da8c61cd2220af6bee8cf43c13c60fff22e882c4c1e2665d1afc082bfa8ba30fff38e8827fc1e2e0ff73a305c74613c642d105c683e34089a0d1706fb83d7c11fe0fd735688243495c20d1530485ab46f68209b518c382afc11662f36a168d33441f6e097707879658299a30fad04f19ad446a1a7d51068a822ccbea20a4307218344c126e09b518c39cc42bea34ae127c083ea478da0e0706868326c163e0f4717d95ad46121a635106cb83a3495c16351bea8834549c217d51a78897b82baa30f5107ff911441a820f310458826241b120f3702078343c191e046936308d32c121a08b31e7f83d6c19b60edb020d8346c193609fb05e38351c1a4e4c5106d6826b45f6609e31a1d87a2a98a32a251b7882e8c1a1a09f6a228c278cd0a20b1339c85a14613c60fff39c882e341f1a0ccf07af825fc11fe046930488d32c121a08b31a065ee461c0a090507cf891da97230d1527885ce4613c60fff36c883c4c15fe046909595b646b922778104f183ffcdd22) (ReplayFast.packedGroup 1 0x1e87810041fe20fff35f88320408620d0907d382cdc1f6e097706fb83fdc1c1e0f0f231882ae41d7209b9075b832dc08ae)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 88 ||| neg 90 ||| pos 92 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 88 ||| neg 90 ||| pos 92 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 88 ||| neg 90 ||| pos 92 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 124)) (b22 : f 22 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b65 : f 65 = true) (b68 : f 68 = false) (b76 : f 76 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b88 : f 88 = false) (b90 : f 90 = true) (b92 : f 92 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 65, 85, 90, 113, 131, 136, 153, 155, 169, 176, 181, 184, 193, 207, 208, 249] := by
    by_contra hno
    have : (pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 88 ||| neg 90 ||| pos 92 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 131 ||| 2 ^ 136 ||| 2 ^ 153 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 176 ||| 2 ^ 181 ||| 2 ^ 184 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 249).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h176 : (2 ^ 176 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h65, h85, h90, h113, h131, h136, h153, h155, h169, h176, h181, h184, h193, h207, h208, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R3.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L1Data.link m sz extraU0 extraU1)
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b22 b32 b42 b45 b56 b65 b68 b76 b77 b84 b88 b90 b92 b96 b103 b104 b124


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x19283dfa0efd037e0d7e82bf602fc1cfd067e813f063f7047e007e87df41ef80efa1b7d82df00df43afa0d7c057de197c097d00be879f01254112b073e004a87c541e280e2b819f06c54162a03141d15068ac34f80a2a1915053e048af8045009f438fa1e140e15030ac3428142a0215063e023ee1c140c15020a8205000543fcb07f203f2821f400f837cbc17c807ca1de506f202f2867961fbc09e500f287b903b9703720d7282b941f7805cb0e7203de86ef419c809cbf0c720472803943ec8177a0f6581d906d9416ca03641d65c07781aca1dbd02b20cb28259601640dbd0f32816f066f7826f03994037a06641ebd0d32c1d780d7a1abd055e015ee0a6402650e5e871903196046408650032832f07e97c1f480f4a1ba5025e0c5e822f606a41aa50552802f00a970e52065287cf40948314a08a5802903cf40e7a1f241b3de0f240b3d039286c902c94064b0e920692814943248124b804900cf43a7a06241a25828900894384a0c240425fc1048004a1fc507e203e286f160bc403c50ee28371017170ce204e2807143d881d8a06c586b102b141a7a02c41cc5e0cc408c5006287d103d140a7b03a20da282d143278068b8751035140a8a1944094500a2c3c881c8a06450d220122f871103114088a093c013d0422c00883f0a0f8503c20dc2e0b841e3d01c28761036140b0b071e0cc2826140c78030bc3d081d0a06850d42054280a161c840c850d1e828f012170442004281c143608160b011e0182874141a08387bf061e021e820f40a08007a190587f703f74120a01041e05c1c080c0a040503ee040286f760bdc03dd0eee83770001787fe03fe40bba19dc09dd00eec0ff037f20bf901fc0efce0df805f90cfc87b7027e60edc01f9036e83be01be7c35f035ba0add016e0e6e833760af802f9026e8637073e7046e006e833e43eb809f218f9823e03d740eba00f81b5de0b5c1f7907bc81de06de416f301bc01ae875741ab83af3835e015e432f209780179879e039e40cf21a78055dfe0a7802790e3c831e011e410f3003c0cae87ee41f7012bb81ee06ee41772015c03b90f2ec3b701b7205b9072e0cdcf04dc00dc87ae41d7035720ab980ae072e4317208b800b9c3e701e7207390d9c059c80ce6065c1a5d052e8097034e7c0a7032720939009c0f1c838e606381a39051c808e070e7061c0e2e810e400703fb20fd9831701f6437b20bd803d9e1dd805d9022e86760276403b3042e0f6c83b6400b80db387e706b641f3a0ad8079d80b606e7439b20cd804d9f86360236401b21f580f5903acc173836b20b5901ce01ace1d9c0d9d0eac8356016740ab30cac00ac879641cb00cb3c34b014b202590cce04ce806761e9c0e9d034e86a702a770e2c062c80a743938193b024e044e8027408b010b3e1f1c1f99078e81c706c741f3303cc058e80c743a381a3b814706e641732191c03990eccc1b300b32091d008e0f0ef070e030e868741438043a1999826607a64383a0e980699c3530183a0a99014c020ec3930103a001d064c024cfe089800990f8c83c601c643633058c0ff6874640a3012338046078641c3206181a1907f6c0fd837da0bed0e0c060cf020c040c80fb400303fd20fe9877b01fa41bda1be80be9c07d03bd205ed06f40cf6827b605e801ed04f4807a07ba7c3dd81dd206e90d74057480ba60eec06ed0d7682bb00bb70e740e76833b419d009da04e9863b063a411da00ec08e9e00e81f690eb4835a07db41edb02b403b6865a436d816db80db075b41ada0c680469821a001a43f52056c0fa9f81ea065b412da1ba80ba900b6c3cd807520e6d03360d36e0a6c09a90136806a07aa41d5303540e3686aa4155018dbc055039520ca902540c54822a600a81f29023683ca021b70d94003687eb416501f5b019403d6874a41a500a53e192809290094878a038a40c530d140514808a437583853830a010a4105200281fc907e4c0f9037920bc901e40ee4f06e402e482eb413901d920ac980eb076b41b5a02c805adc3358399209ad06640264c3190119201ad0f560fa4ff83d201d2436920b4803490ea4c1a900a92194904a40f24e0eac0e4903248692029240d5b01240d568712418900893c1090155a02ad0e56002487e260cac0f8903c486e202e2701c40256862b43b10115a00ad87cb03cb40e5a1b2c0d89f02c40cc4826240310165a032d874b034b40a5a0e880689c3510151202890e440644812260888192d0496804b078b7838b018b401121f080f090384c36101612030906840284e19081a2d0516824200426022c1c2d0616878203827e0608042d0d04820b02824005b01040fe68302408101013800203f340fe207cc1bcd01f8c3be0179a03cd0ee606e6f02e60ce6817c433e013e201f187bc027341de206f00af1c039805e21cf106780278c31e03d9a0ecd036607b8f86b302b340ee21b700b7101b8c0598399a0ccd02660eb8e18cc0d7102b8865c025c4119b006600b8879c41ce00ce3c34e03e9a0f4d03a60da682d360a70034d0ea6871c03537063802a6811c410e0329b04a600a6879341c980c9bf801c07ec41f621a4c0a4d0126c3898176203b10ed806d8e05b019b104d8806c07ac4189b03580d58811340560109bc009819621f8d0c5807c681e361b8c08b105c680e30763700580f9883cc41b180b1a1b3182cc00cc43a620d300531f0c9804988663413180262018d878c07a341c620e8c068dc3518151a06310d180518808c61c300c31021880a3000c787f403f440fa21bd00bd101e8c3ba01ba205d10ce804e8e01d01ed10e46832303b4606d0048d044686b400237e1f0c0f0d056880b401c34361b0e68058683344061809a386340234401a21f501d0d0686c1ea00a1a07510c860486f0da805a880d443aa01aa205518654004343c1a0e0c060dc341812a20a0d00a80f28c0418381a0c0d02060728f819406944101a0a50000d0128c3fe838a20ff503fa0dfae0bf403f50efa837d0114410a300280fc883e440be80f23c372033ea0b9101c80ec88364609f401f50f7a83bd01bd70d7a057a80bd439e83323067a027a8264403203d23fc1d200d221a9105480148863d61c900c9104488024023d70f88007a87dd41ee80eea0f1181c406dd436220b100311e1d10051105ba864402444022301ba070881844342014238084070443aea0d7405750608c082032ea097504080008f87f803f840fc21be001750f3ac17c007c20e75033a0d3ae0a7402750e3a831d011d410eb003a0fda83ed41bc00bc3c33c013c201e10f7003da86ed60bb403b50eda83b8036d703700d7082b8405c039c3067002708638411c001c3f0fb007b081d8436c016c205b5866d00d84136a1d6001b5c1ac00ac219610f5a04b0805861e600e61075a819801ad786ad02984156a02b41cb50130c38c018c2046100300fd0e0fa00cb5025a862d022d600b41f3503d086e803cd7c174007421da106d002d081cd61b3401a10f5083a802cd703500d5080cd43a6815420d35814d00a8439420ca004a1e18a008a1005087c803c840e430c9a049a804d43c681c6b86c8018d4164203201d2183480148432421a340a35fc046812421c35061a021a820d600341fd507ea81f506f5700900f10838840c4034420bd580f5077541baa05d419d5e09d40a21011087080308408430410001087f041f800f8386f002f04078201d41dc183700170433821ed40ed5f036a0d6a8270403803d820ad580b503b040d821ac00ac1c058039aa1cc1066a02608630608c000c10fa083d001d0782d000d0409aa18d408d50ea0c1a800a82194104a000a0e1e4000d507208190069060a4002410e20831001107e1f540f5503aa86d50210416ab01aa0020875541aa80aab87e003e0432aa0954015503c0c37003caa0e55032a05c0f01c00ec08695414a81b02025587150315408aa05800855c00a83302098100c00f40c1d003f2a06810d400540f83e501e5405021b940b9501cac3b2839020d9502ca0640e04800881004087c003c040e030d80058080c0432001203c33280202099500ca0f0087a560e0006010d0083a50280701000e00830040d28352b054a020080a5439281003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a298ec982e4c3bc6222985198754a785308710f444b0a6100209610fb08560270531f5d0bc987bcc17e6080b04f985fcc1816099b042d8756c3c363dc985c9820f46b9309bd0ab18e72615461fc30ea94c7262ac61d5290e4c5fcc14353ec9846e8824414462e089364c27cc2fe6081b04ad8766c62213cc9846e826d418c20a030b264e32611ba097d1e244c32610020a610eb0856025e930c4b0ff9831aa4e930c5f0aeb85efc139e0a1f0edf82c3c11be09b71c44822ba52931f5d0436879d42f560c6b04f987fcc1036165b1924c20f44493176305c94f1263afa1eb29624c23742d2a20490b118593412061ff89024c7e4c6f122f8985d2820ca6f131e230b26875cc3f420cad0ada48e262e7215b90afc4b6262d0638889ac4c317c2bae17bf04e78287c3b7e0b0f1b84822ba6d1309f30f798560275131d630e994aa261a060c59055c48a2611ba0ab9040185ce2691308050502830da7113174d1b844a2263f261fed0559822327e13081b041e4bc263bb217389b84c89847ac220e11584c5a2c131609f306058206c12b6179b18884e42613e6081a9484c79943aa5310991588296a42131fe3041e4f8263ac60b929704c580c3ae5360984aa820f24c131ee9067085d342c61320992048316a441309f3042d4f02610b62c0984f985caa6813159b1204c77cc2dd538098bfe87b12501316d50f9a855d2401308bb131885f6c3fda27f1845385d7277e33cf1040e8ad442eba1ddb0b938229c2bb609bb04ed85f6c14f608bb0f54855c42a820d311578c56843f1132f18eed85eec18513cf19db88ca8416ba1f8905938229c2db617db0edd822ec18521e6906984edc63f2621710614876ec10f616db041d82c9c15ce29718bae87fb45961217185b4855a41a621f890f9d8e9c63bb609ba9538c7e4c15b615db0b6d8776c164e08e71d688ad4250e31f930edd821ec2db6083b04c382c9c15ce16950bae82d743fda35d096d8c5da44ba216950ff685e1c2eba083b06534fac62cea2eb18ecd8dac62fe6086a9358c76743ed13ab1841e8aac62e8615a29958c2b443e6122b18bf98766a7963352106144b2c62b3a08329a58c2644163d24b184c882f7a71631f930bdd8761c3e4e08e715a8830a416ba176905ce85a54466316b304194f4c6132209de9698c22c4167608bb0b6d85f6c3b7608a711684f8c63bb61d870b4a4d8c67fa216949318c7e4c167608bb0b6d85f6c3b7617670453830a410660b9d05ae4c0c62d720cf89018c776c3e753fd18472820ca5fa308dd0bca82154163e081d0bae8e64416193dd184ed8231a5ba316951ae8c55cc106525d18fc982e742ed208330b4a85d9c2db609869b68c776c3b0d26d18eed87c9a75a30b5d0ff68cb46173a08329168c30a416d20b5c9668c2c9c114e0ca70b6d85f6c10761dbb045d85e1c185217310eb485a5256a31f27047388d465c02175c9ea8c23743f2616430aa182cbc10de1dd90ecc87a943aca1e790efc82fec54a316db06034c94613721fb89128c23742e320b170bdb8563c129e39c10b9c881463bb60cfa9fc8c776c40812f918400831242b020cc90650833a42c612391840087a842d420c449ac8c5ae4608125918b2a85fd27323341104634a646189217930ea98256c16b609f3060587c6c2a9608c31148c2c4419913c91850d85fcc3ab53491854a8b80412ba17671848c5b6c164d20918ace8288c2c992f118619820ca6e231f5d0bc987bcc6a223d609988c7d742f26164b11308d44613e61f8304218d50252231e650fbc4c446414230109088c200468020c489708c5fcc17e5361184008798446413a118b7a87dd254231e791908c276c2ff522118f938776c60412c118aac854e2682309db0b934904613b617069c08c5b6c15b615409808c7d742f263be104218d78451421d529df0c7d742f2616a304d187e0c5bc31f730ea94d7863eba1793042188e8253c31f5d0bc98768c2dae1e0f056787fbc137e22611eb0883842d16098b04f98302c1036095b0bcd8de8241c308010624899842b020a510f30858c46d4216e906644f5863eba17930f7982fcc101609f30bf98302c13361d5b0f0d8de824cc30c490bb08ea846d420cc89130c7d742f26164b04a58552c13e617f306058266c14360b5b1bd0c82843aa61f7314508268c47430bc3041e4f68618921fff0f77833224b430b5d0bae8a6863b3a081d06144868617d2081906144ba863b760c289b50c33a43ca216309d50c5ba412221e309950c5aec137616db0eed85d9c3e4e38a1970082d7251431f7305a18568a414317730fe18268a5e431f8904248342476431f710aa04ac862ec21d550f3a48c862ec215809e90c7cec5a8208b09a90c5b6c3b7525218ac08786c1816080a9890c27cc10b61d929f10c2374187208030aa08208415712a218ba1877d264430ca90bae488862b060cb89e10c5b6c3bb60adb04dd855041a121f889810c26ec19f627c10424820842e7127c18aed826ec2a8209090fc448f063e7617bb0f938bb026b833e410eed8e7063e7617bb0f938239c5c022ec1845887cc416ba175d05b482aa4185122c18f528766440821ddb0bdd857ec3ff61d870473826e45c021fb90b4a85a4456830b6506144cd062a8223418b5d8f5062db60ada96a0c7a444301354184cd85a8a4a83167d0b9c4e5062f8a1e830e9c4c506194a09c5068a4f9062bb609bb0fc482124748309091520c5dc42a8132418fbd82bec2db617db0edd856ec185216090fc44c106100a17789020c23742bb60cfb048387c1c2d4e1739055c8200c2d7a0c7d0fc2876142ee2090518c0c7f642a8121818f9d8fa062f762e818f988da0615a20c289340c23743f3208590b5e82a9c2d4e1ea70b6d8776c10760b3b0bdd87f6c3e622f01861485d442a8127018fc985eec2cf61d8704738b8042d2a1f650472830a4106616911080c75c4183a1ea89700c90043f253601849885be43f713a018aed8241c3e0e1541048285dc42b09340194008560248030cf30579820ca50030bf30bf98252c1991) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3b0b6d8f2563b762c9595a088162692b163904da83182712b17bb0abd89ac4185120958f948562413761ddb138ac7cec3e613b15845882cec2e7608bb0b6d8276c2fb60adb0edd879ec2ece0a7b05c38229c2a822e011e0a830a416ca16091bcc4f0563f261571100a85aa4183a28158b4a85d94106520158fc987aa43aba17a5165849f963cb21dd50b104af9669521e9299f2c5a543d52176516f2c3074106535e58ac4897962c120c289cf2cfd943bb61f3b0bdd8fb963e6208b1056889b962d220c289d72c26942d292ae58b6887f3a65cb1eeb0bf9855aa79cb24790ad14b3963f7a091b068d827cc3be6095b0acd8e7227ecb08dd06918576c13760cfb0f8382e9c2a821f990bb882ae4451217390ac482e0c3a8a3e65863e85e125ccb1f930fb6823b4193e0baf04ae89b447c813c658eed87cec11613465862485ba419d20cc89432c7dbc2cbe0b370ba6883825f4b3e410eed85eec3e4e08e706148b8043b3a0b5c96d2c23744d4a3f250f9e8335c141e09df0437830fc5d7223249352c7e4c3eda0ced0aab877dc193e0adf05d785f7c1a1a1e6d0663882963bb63e409f92ccc94624a2dc506878777c504a163e9992c217c5d892325846e87cf4117a09df0437830fc16123fc49892c275c3cae3545064b4b8962d7636258b6d8221a4c4b0adb0aed85b6c3bb60b3b1f404f09664821f890b9c85aec3f3238109412c29bc16122eb91fe2c8ce46eb12fc5846e85c642f6e0a8f0b278253c3cda32410b9c4b7165d8a26c50ad8876c413ee169d0f368fb1665420b889762c7abc6a8a1f1e9362c7e4c7a8a3b451b428b80410661fed0f36876bc2b4a1eb31e6c85b9c185216db05b28582440b13b458fc98dae46d0a23458ff6820ca7a8b0cdf0ad78d5163cda169d05848a51665421f8898a2c20045fb20cf89f22c7d742f261f83042182a8a748b176305e64a9162d321d389922c776c19f616a714224b1162b461d9b0bf98296c44912845914485af2608b1fff0ec98216c13e608eb04f585fac119a3385854e85cb2470b1f350b5e4f6167d6215a296c2c2ae4451225858ec185af2730b17db04534a616103a200898c2c55543e9921858fec821642e712e85853a87d326d0b1767047385b6c3bb60b3b0aed822c4590b0a910aa04d2162b0616bc9242c2674185138858ace82d72510b1f9305b285d9418520833043d820ec15cd3b058b6d85d9a560b1f210ac04cc162f260b93042d8316c13e61df304ad87d6c3a661d529082c2c1c2e0e16db04ed876ec2ece158710d08a162440b0c4904ad82d6c13e60c0b0b558552c5bf13005945482e4a400b08010fae85e4c2b021ef31c14827cc3f06084304cd82a8a5bf30cc90b32834524bf331590bc94e7e62f163c2894fcc20046e22158090fcc2b6c2bb616db0eed82c9c11ce38a0957ccffa43aa532f98bc98754c1626155b1a7cc77cc3f3524f9842d8296c13e617f304ad8766c78d12f7985c987ef418b61df3068d4ade61816179a99bcc7cc445b216c69ebcc76743ab92d7986248c6a4199125798ea685d0c52f31e7517588568a42f31df304b54f9e63d6a15ac973cc5de43ef208230ea84e9e62f261fc31af0889e679221d529e3cc20ac103635e1067c491e613e6099a9c3cc216c3cb609f306058592c149633b89bdcc27cc2c963d289ddcc94a4615233b99e9487a2247731f5d05de856f46b730b9318848568a73731d930efe8216c13e6171a9f5cc7e642c412eb985b28e8e26d732b510eed8576c2a820a91045882cec117616db0bed85d9c114e2350985ccace43be60c5b11244bce63bb63d209b9cc7cc411620ad116d44ace61a362238999cc7a142d8923398f4882a445cb20b650614876ec2f7616db0eed82cec2bb61f31131cc23442a813a39856485c245cb132398aaa85602447317630fde4f0e610021f5d049a85a84107a1689040d827cc2f153fd9842d889225fb308a10fbc4df663eba088b04158206c107a35e1067c87de415b209fd0ea88764c621239a890ecc5ae410b609f30be54db662f9616b8936cc30a410a21dbb196cc7cc445b316db059d4f3663f261dbb043d85b6c107616e705738b80410661fed0f594dd6611620b3b0b9d85b6c13b61dbb0463830a4103a088c92acc28cc3c6609cc94accf7442e7531598a998273242b30aa3188482e4a5cb320590b6d82cec11621f31054882b4411a22c598614855042f761ddb0aed4a1665c021694982cc28cc118520598edd879ec185237998ece82b443ed13b998ea18b66257330c49047c87de410d21d5096ccc264411621ea50ecc8a8442e75319986398754a433317930f7982fcc13e617f3042d8d8643ab63a28914cc7d742f260ba30b0782e4c5852085b04f987bca41331f5d168c833f43b26085b0f2d827cc1816164b0525894625a3325291854894667a5216889c8cc754c3bc60c72988cc7ea41a2921198438856042de20cc89b0cc7d741336085b05518c86619fa1d92910cc7d742f262fe90551833f42b861d930ea98216c7fd309f304ad4bfa62f26099b0ecd827cc2fe6095b052d8754c3bc61d929af4c560413e239e98fd88332253d317930f7982fcc13e617f304cd8216c3ab60aa31974c764c2b661d529e74c754c18160b5a9a74c200418921f5d041e8206c14361e1b04f985fcc1816178b04a58202c7a522c2916b4c5a243d1225698438892a419912969859d85cec2db609db0f7d8d9a62ff632509334c329413313a698f3287f0c68d132699cd48754460613c698fae8d7242f2534698fae833e410560c2b04f9877cc1336085b060d82a8c77530b9315d4c26f4107933a985c682c3247530991059d822c25b531e9106144d6a617060ab892d4c2f8c515139a9841182534134531a98fae85e4c2c96094b0aa5827cc2fe60c0b04cd8216c14360b5b1ee44d2a62ec6083c9254c5bc418e215809454c758c3aa530a98bc985e2c10960a4b04f985fcc1816095b0ecd8796c4c513d29862482ba411d20cc89294c5e4c2c96154b04f98302c1336085b05ad898a61546) (ReplayFast.packedGroup 6 0x1f3b0f3685b6c3bb60cbb04dd87c242b112803846e895f4627a0839157e8550415b61edb0aed87f6c2db609db0eed820ec17f6237d0bdd857ec3d4e0c2904dc85af43e5217990fdc4abf61732377d0614876ec17761fbb0b6d8276c2fb60bfb11be877ec178232509bbec55c42b22237d04ed827ec6cd1237d8f5d8561c2b120b450b4a495f670fa16db056d876ec3af61efb0aa0830a41372273d05cc856443c721fb9114485fec13b608fa9c3ec5aec3ef60bfb04c382c9c2d2a39bd0aa089cf4173222890f1c82dec13b60bbb04fd8e4f2737b1f930f6d8576c4e3a09db0eed879b415761e870bdd87c2415ca0c290ac4855cc19521d5c9c5ec2b6c2bb616db0eed82cec2f76373d9372822c24e7b0b990b9c87dec11f616db04ed876ec3df617fb1c9ec30a41372243c989ec76642e7220410fbd8776c2db617bb0afd87fec15b60c2904dc85504487b15910fdc4e0f62ada0b6d0f3688032407b1f930aed887e43bb61e9d0bdd8239c56a223dd96f2830a27bbb08e10ab0893344bbb080104708927253bb08f30609887763b26085b04f9858ac2e56160505224ab764e3a15410bb88e874109216bb0f5d85b6c13b61dbb0f0385c1c3cce0c29048282e142fda0c1d0ac28f5763cb209e296aec5a0c6e11355d8be5820ac6b21395d8fe182a943aa5315d862485e4c184a0a1f0479834524cbb08010b3082d842b01325d98768d3b244bb081d1e584f17610020c490f798592c70bb35ad0ac04a1763b7a16fd041e4817614ca1d529fcec5d343c3d2f9d8b258252c13e617f30ae58286c69da1d389ecec756c57992d9d861182d0c1545259d8514830a2733b1ef305f98202c13e617f306058266c3ab61e1b15e68eac2653b1f5d0b45896b413e617431f84492762ac215809c4ec7bcc13e61e0a984ec7d742f2617a30431829126e3b17f1066449c7615b615db0b6d8776c2d7617bb15a8821244a3b0ca906144e47658120a44948ec20042be21ef10ac0884443de60ae91bf64e87656a2175d0eed82c9c2e4e09070b6d8276c120a1dbb053d8915418520cf10f544dfb613e639f893f6c7a842b013bed9776854e257db0c510f88820c247db0801062487d7418020ac10aec820c42bfa09fd063485cb25ddb08010fae875645822083d15228560245db16890f44827c44b9934ed8fae87c0c665938ed86058a3b63c36083c9876c302c3c3520ed8aaa879d27edb0c710aaa8b7326edb1f5d11d68af343cea16750ad1856f467592d6d8b4a8261c170e16db0bed888d4117608b09f36c78d42b012e6d840087ffc1a2216c106608c9b62bda17cc9136c33bc78db08010f3a859d46f5a15550f1a8948260db15bd057e820f27f5b3709195688eb26f5b1f5d0f3a859d412aa33ad8b1a820f2475b1f5d064185c0c107935ad8628833224b5b168b04c5827cc1816095b0bcd8c4b25d5b08dd1b56c5c643e3217389d56cffa42f552aad84a8858c2655b081b050d8786c13e617f3060585a2c1296080b1070482b65c221d5a9f96c27cc2d161e309b96c91e42c95272d852c85502765b0ccd05564acb62d3a155c9996c2a0c1079232d8aa0879643f092d2d8b7885a226a5b09f30ef98256c2b36312d95e68568a425b1ddb04734f8b62ece08329716c75c410923c2d120887aea545b08e7041987c9c71093c2d846e85c64193215849216c23743ffe17950fca875bc2d3e1d9f042f89f362c7a1d3d17a64af362f26177316f048f3613e608da9ee6c77642bf12dcd8f3a8bd243d1125cd8ef8831c4422129cd851a85602639b0c29066887cc27d9b1f7b0ad38db3617060cb89366c22c452b20b0c9566c758c660932cd8b4888b363b321fb89e66ce7042aea1ddb04a349336433220049c66c5b443e6128cd842487e243ae225e49fa6ca5c416b92f4d93268e5342c120c290edd85b6c3c8e354d1f268de326a9b09890aba8ee32729b3c950b6d85aec3f123e4d85b68ee325c9b0a5b0ec94d936123a1d5c9326c7e4c3ae209a50b48822c41676173b045d85b6c13b617db0bb3829ec170e2e0119f24de361092278d9d388e702771b0d2311c6858244b19238d86918d6543e620ad112c6c30a43b7616db0fbd8569c7d1b0b831746c76641571368d846e87e4c401a08ed0676874fc2e7e16d305d78d43412121fd9046887cc416761f3b0b6d8776c14760aa7067d8d2542e722d0d842c85af26a1b0d231fb28776c3e7609c7053387cc4116216d106488550415b61edb0b6d8276c3ef616470ecc88a242b6a09230fc648036486a2ff49ffac20ec3d4d2ff5846e829bc155e086f183a823443e620b3b0b9d87cec117616db04ed8776c2fb60a3b0edd8781c168e16c7055385d9c14f617070f33826ec19f608a704828b80472ea17a1050487e8474ea1739065c830a43d220859067a85af417fa0c4c9cbac56243ae20c29102c87674162a3cc913408810274eb17a104c4828242e720c29042c82694402a0b85060e8278a60eb1f931c5a82b2415a21d9d131287cc42a820b3b0f9d85dc43f3216db0eed881043af60a470b6385d9c13ce09bb067d83254162a15a50ac485ce4451208331bc4878e2716b3535045882cec3e7616db0eed82b6c19761dbb04dd855043e120c290ab8856226a6b22350b6d85aec746a15890f8482aec13b61edb05dd8b0d2746b0bc10eb88c8d64c4a1540911ac2b6c3b762c358aa08224418512435846e87e4c79aa0c6305318798c3ba636d51fb28776c3e7617bb045887cc415a20c29044887ca4134a154105c282b6c2db60b069b6ac242411a21fd90f9885b146c4a0b3a9e6ac7e4c572a0925069282c9411a61ed316aa87cc416761f3b0b6d8776c110e3f65048487f6411892d5584688fd943bb61f3b04588915413b63f9504c4832442a820adb0b6d82c1c2cce158505c28216413c524558f6d85c1c2a8217c105e0856127f2b0c870eb382314158a08390f894ae5673ca339584848da5411a20d311acac2cec3e7616db0eed876ec137615890eb88b2526d2b08d1104a8aa52752b17fd0b624aa563e62))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0b0b4585aac3cd61f1b04cd87cac1296166b0f158202c199234651a0d87e9416ca1f6504d7830bc3b8a0c130682834542c0a0aa50594824a4148a3a790518878c411b21ea30aa885604118608f5046082fd26837301b100d833ec3f320ab8980dcdfac40371ddb0ec38bfae3d4a16949bf5c23742bb60cfb0b538550415720cb9061c8b4326bd71f930ec387c9c2d2a16b30eae487ae3f260b73057987c54192a0cf3052e8b84c67662d2b1d95883ac16be091f0faf87e3c721520eb840087d743f26254b113587a54132a159505ca875dc171e099f0bcf87c0418be171f041985a0c3ece08e71a918276c3bb626730fe7489ae3eba1f9314558340c2d06170306418297c2bae17bf04e78573c161e0a1f0edf82efc3f7e083d04198206c14361e1b0bb38239c13e617f3060585b6c3bb6168b04a58202c3ef615db1070832e42a820bd904574a2ae3f26262b052f8573c177e1fbf1f158d6227657093704db874dc2d06254b13154b4ae3f260a051a4487adc2a6e0837055b8f8ae10662e2b8fb38b9cc11cd262b8fc98d52c68561e190ec785d3c159e390a9a15c20043f26294b0500858042ec220cb15e585b3c3f3e15bf1c854af2e799617670fb385b6c13b61f7b04bd8872c3e9e159f14794872e66e63c730ee28bab4769628f3042887abc2c121f689e65c7e4c10661783061f8b42c78e61dc519054832e3b4609bf0b1f8f1cc3b8a31f29da5ccdcc78e60c150b1887a2c6d623c6c9aa5c852c3f25254b8fc985d344295294b8fc98992c42971eb70a9b820dc156e390a9325c7e4c2e9a344b048b8765c3eae16d71c854d12e10021f5d0bc987e4c5b16318b0ed182e8c2f4616cf0fcf856fc3d2608331e458216a5b171f930edb82ddc101e1e0f1c854c62e10021f93104585e0c3e9e159f04df8f9141066099b1e45c239c13e61ddb0f798576c2b02308b8f1085502411733731e398771463e6210b14858b42c4a16098f16ae8223a5a171def16ae82cba4a171f931c85ca3cc1065290b84b78b574105d210b8fc98c82c106617670b6d87dec5d5a2ff29905c23743f260d230f218550c187a093d0437877643bf238f306034bfce11ba1f930691820cc2ece28f30b6d858f43a7a1eaf0fbd8569c3bb236cc98f9c23743f260d2305318798c147a153d05378a7842c121f2f056287764110e38f38b6d8fb3251e71f6704738276c3bb6097b0aed85504141209d10fb44cdce3f26163f061f87c7c19de164f04198b5743ece08e70b178b9ce13b61ddb1339c25ec2bb61541050487b443ed13c738fae8b44c3b260b930ff185d8c107a2073840d8786c13e60c0b0bd58202c576736111e364cece3b021f81042087504766617830fab8203c2e9e1def04cf856fc177e0c3f05af82adc2d06174d05028b44c46262d5d043782cbc2c1217710ac485aec2db61e7b16694ecce3f2623931e198340c4a6616830faf8aa4a4a6708dd0fc987efc10661767047385b6c3bb61f7b0b53832e4551217d90b5e4f0ce3f2628331c1987efc5525383390198bf4a50671f930bcf8aa4a40671f9305678aa4a5fa708010fae85e4c45a60ba30bd182b5c2c1e16b70baf828fc3d26174d042d8596c13e61ff30f79831ac2b0236110f1a859d245a71f931d298aa4a59a71dd10fb44d34e15e21e6904a2825643ff130d38b7e87b6241a7085b052d8596c13e617f30ff987bcc1036095b0ecd831ac6c22376c92a9c7bcc2c961e8b06358854e2b0236111a32859d4194216309d29c23743f260a630f3185b5c3c1e09bf0b1f87d7c3d6e174d168988c4c14de160905628221c2db616bb198948e4e69123a930ed185b5c3c1e0acf0ff785e7c137e1fbf0faf87cbc5b121eb69d49c7e4c55270833108285d9c11ce16db0eed85aec2cce09071f894c24e10b626c9052d4fc4e2ee215890b048241474023d5d05c24cc4e2ee215889189c771418261d929689c216c2cb609f30ff987bcc10360c6b1b088deb25c271f9315718e78c502608330bb385b6c167616bb0f98822c43cd231029409c23743f2616430aa18f78a5fc71f310bfc89f8e54a20b3a9df1c2a443e1a2959045848f8e13b6173a9ef1c920c1922173b12f1cc84414f139e3846e8fb8c3e7a08bd14714fb8e3f2608330bb385b6c167632b09571c23743f260cbd055e8318c3cc609d315b18a38e15a230e38f9882cec2db60adb0f3d8550414121f6895b1c920c19220b3b0b9d85b6c13b61e7b0f7d85fec2e0e2663066887da413120b849331c26e417321fb89531ce2c43bb609bb0fc4855a412d2246385ae85a54194e083b0bc34818e11ba36a3064a8b8042ece08e7067385b6c3bb617db0fbd82fec2d4e1dfb04dc82e6443472289055c8b48c10f136a38f528ca8a4d470b870bed822ea554734a30fc94ca8e3f260b9910208776c694715fb0ffd8761c3e4e08e704dc821e42d2a1769067287574196608329991c23742eea34231691c21f42d7935238fff831d42f56086b04f985fcc171609eb0bf58766c735220a1054e824b43c5a0c1304044d08e11ba15750ffe85dd250470c490b258d5743ca20cc897e1c5eb43cbd37c3970089f0e2ece0ae70b6d820ec2d760c7b043d830a42b2215710f5485974109121c3846e87e4c2c861543106182db416be3889055b8e2f42a820b991241832442e763211063c4830e5c86154105cc8d50c18521dbb0b6d85aec17f6084905e0831e26a871da50ac8855c42cf208490bfd8276c3d752e43856d8576c2db61ddb0b5d82c9c2f760849128e85d72688708dd0fc98348c16a615730eae82aa4103a1fb9053c8ee0e2afa1ec295c1ca00c4b0615410aed8776c2f76298292c1caa0c630629838ed2830a263071dbb05dd85b6c13b61f7b05bd82e6442052a838ed2830a42f761ddb1f2082db47ec924838648822c2710708491d388ad4261070bc1041087ee27e071f930edd82eec2db609db04c382c9c3d0e169505ae855cc15c925038ecc85ce2720708391d4a832e262070bc10ac44840e2e7222890f1c4b80e1122157104588de341676) (ReplayFast.packedGroup 6 0x1d530fa18213c103a1d711c414c4be189217930ed6879b4149e1ea511898323c579e0a290eb8833242a960c0b05ad8754c3e86084f040e85e443d521d991fc8859ea579f0c290edd87eec2db617db049d82fec130e1dfb0b4a826e4510a0879053c830cc14b208c3057a87e42459f0c490bc987e4c2c96082b04ad8332460821d5305148214418661f4306148213c3b760bbb0fdd821ec2db609db0bed820ec17f60b270f63877ec15ce09b90419856743aba0a4d0b0687a9414f1344f862487e943dca15e505bc8ce3c13e6164b0664828a4185233870edd4ce3e2f26168b042d828c453220a3305c9876b43d4a3cd690c7c31242f261fd71787830a414520cc90b258552c13e60c0b04cd82d6c2b4620a10ea987d0c7732084e9787c5e4c3b7617bb0b6d8776c167616bb0aed8903c13e6088b04158256c5cf21ee5043287994191e1d5311078f9043b5a3b469107c568c3e86084f1a07c26441161240f842d8bbdc10ca08b11e3b8323c6f1a0bc113e049fde18920a490b328e3dc3fae29770614876ec2f7616db0eed82cec2d7615db177bc22c43e620851046885de42a82082b05e0827cc109224f7842d8f1da71ef17930f28833a42ef2082b0615827cc3be6170b0b458266c2ab60a310ad1882843aa639778fa187c4252ef1fd7183b827cc10b63c77138e8de34426e0ca9193bc22ec730a175c9e3bc76b43cda0b6d052788c4c572a0c8e983bc5e4c3f26082b04ad8c1043ef2085104e187f0c3aa60c330f9882cec117616db0bed82d1c2d8e17670453820cc2b3a0a4d0eae8207419e922b78624832545c02176704738339c15ce16db0eed85f6c10760b3b05fd8576c3bf6087b04dc830a4145230370664859944c6e1fd7109bc7cc4116208d10448855024c6f34650f2885de4105609f30b458266c146215a30f088750c14f130378bc98592c2a9609f306058266c16b615a310508750c3aa61f43042785e4414f139d784d482b246eae1dad1fab8b8042ece16db0b5d8ab5e3f1232d78f0488b5e2f5a0a4e9e6bc7e9410ca16950647882943b0d28d78bc98345472ba1f789fabc7a9454c52f57843685e3a6eaf2a5713abcb8042ece08e70b6d8776c2d7615db1aabcc55c4aaf1e6d05b6855b443d531578fc48212414122a40972bc323c46260c131e048791254af37970fd282d9412d217690647877145f2e0a4f182bc8c4c1826391d042d4be5e3cda29449bcbcf25c13361d9b04f985fcc10560a5b18cb8293c3cda399784ce8782452893197987388c4c3dca0c8f18208582410a21d990f528fe4471293c97846e8568c3a861d9d0f5285a54130e15870b6d8276c15b60a3b0f7d85b1c154e17fb04dc821e414b216590aa085af4141209d11e644f85e3b321ea50b4a8db4440813a178bc98554c2eae1ff71f228766c68ce17f30bb08555410d61e74900bc7d74179a1e9304aa884224fcf1d990f528fe44554533e798738268c2b4620a112b38216c13e6081b04ad8c04243cf24e70fae4fb9e3eba1d9705bb825bc3e3e20d31203881cc134615a31bb38939e17c615c315d487a4a61cf1d9b1da385fcc17c62e4c9bb3c7d742f2620731d838754c3ac628a10f498d59e19fa083c92b3c7d742f261d9305c9856cc19fa1d6304de8e09a4ccf0801042d8296c2cb609f30bf987fcc4aa5346784008266c3b36179b04f985fcc18161ef30b25821ac1316215295d3c7d742f261fff04d18568c6c4e08530ae187ecc2b661d93042d8316c14b6165b04f9877cc2fe61ff30f65858ac2e56081b0ec5834ac2dd60beb0f45831ac3db2083d051882554137a1dbd0ba187f9418ea15ed0be68273412e2162d0f82825143c0936278fae85e4c604e09f3042d8764c17261fe30eb185d8c704f1d531e48820f2604f1f5d0bc987ffc171609eb0bf58206c12b61d5304998758c51420b93041e8316c14b6165b0b7e82bf43b860cfd0ef985fcc3fe60a9d0b65834ac3d160c6b0f1685cb42b320a31063a87b34101215e505428a772768f179304cd8766c13e617f304ad8296c60092547852f8575c2f7e09cf0ae782c3c143e1dbf05df87efc3c7e35891c44881cc480e3b0715e68268c2b4609c31e438b8ac7b0e0a090f6887da43cf633878b6d8261c5fd53d878fae85e4c3f2615410f6d8576c13b61ddb0b2387b1c6bd635fb0419820f413660b430ea94f21e3eba17930fc9876043a8229fb1a83820f42b861d5306198b81c10653b0784ad8756c13e617f30bd582fcc576535078f5e823743f260b991703820cc648a35ea9703c5d9c3ece08e70b6d8276c3bb61f7b0b2387b1c2d4e2ffa9203c266c3b3609f30bf987bcc10d62bb297fdc7d7411ba09a304e18d7ec107a1ebd0b5e82e64451135fb847e856d43ba2164c94fdc20043eba17930fff826cc52f61ddb04dd85dc42b120af10b04859bc72f615810f79857cc17e609f30ef985fcc133615eb0ff58756c13461d531450820f42c6a09131a5d4e5ee3fe224ba94bdc55ec3bce387b16694f9ee68ca1630973dc7d743de6080b04f98302c2f56099b0f0d831d42b4615bd041e4e1ee10021f5d0bc987ffc15e216090b37892ec2b021ef30af982fcc101609f30ef985fcc1816099b0af587fac3ab61e1b04d18754c138628a10eb9820f42bc616351a5dc770c670924bb8fff879843c6a3c6d0bd5821ac13e617f30b25827ac2fd60a9b0f458766c68ca163104d18594418460a9d048985cb27c770801062487d741a063c5b0b4185c0c19060a5f0aeb85efc139e15cf05878287c3b7e0bbf0fdf820f410360a1b0f0d827cc2fe60c0b0b458252c10160cc91a32883846c2208af0b188ea843eca08510ac0878843b3a235b0aa082e6415721f7b067d85b6c3bb60c07052385b1c2ece09e70ec38b1247129235b8fc982b6c3db615db0b6d8276c3bb61f7b0b2387b1c2bce08e71af58e254197208330bec8de2278b70801062487d7416be091f0baf8757c3f2e08f705b785e3c3ebe1e5f046f87e3c11e608830581820f410360c1b050d8586c3c3609f30ef985fcc3fe6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff917008281c13b61f66b5d0c7d74149630a90605833f43cb61d92bed0c7ffc13ea15ecb6d0c7d742f26178b04258292c13e617f306058206c3b361e5b35508764ac34322090f65506862d4a0d14bf50c82b43aa55ea18fae85e4c1036095b3c5055a8616421ed8b350c327418e546a1861a83272f5430b5d1848876ead54315b30ef18aea4154552a18fae85e4c146615631ab382a8ad9431f930bb38279c918154a1901e8267443f144a1845d92b02f14331c9041e5628614ca17e318909f402e1430c1d0f59542862d3a1d5cb050c5e4c1336085b05c98764c12c615b30f598750c154547218fc98761c11ce2f890b4a52c86114a0cc8b990c20cc19ca1694b190cf2c4130d43218bc98592c2a9609f306058266c10b60b5b19748268af24351410bc9564862f2609330b198d6e2e243179305d987ecc3b26310904d15788650e20c290fb28b6c448c556218eec83312cc436c210bc9518863b7617bb0fdd85b6c3bb617db0fbd82fec2d4e1dfb2e10c26e4e8416c2184158256c74dd7421ad6082372a8431f31045887d445909782184ad9608648f209a2b410c23743f261ea50ecc937043eca08e50eb2830a43b7617bb043d85b6c3bb6083b0fbd82c1c120e16a7057388a24120a08330b5e85b8c3b094dc1846e85a54420a09870ec385b6c3bb61e070553833ec2e722289055c877642d7a09052760c31f43b0976c1b36082372ad830c03049159b0619f616a716c25eb064b0a0ab8ad60c766443456ac184688b21295831f31124194b063ea21540b160c7d9419a21695135187cc2d98317930b258552c13e60c0b042d82d6c172625a90ec9523063ae60832b860c76ec10f616db041d82c9c15ce7740b7a0c2f8c3aa54f418ef987e2aee833f4d0fc955d0611125e4134a082014140a1f0f0feb9cd067e5e1ea50eed89c0286831f930b5d826ec2db61ddb0f3d85d9c3b0e1f690b4a82e745f116941911f8c47a92831ea538a0c766410f1514184cd8216c2b460a3305c95790615927c41064a8b8042ece08e70b6d8776c2d7615db0eb8856246ffe27c30aa050906133615a2be20d51043e1e0805188f5310611ce744196f28ad42a883458131c092a043f1216bb0f5d826ec2db609db0eed82b6c2ff61f3b360097204140a1fd70ed285a44126216950f7c87d443f72538185cc85502c7031e6d05279c8043ae2158904dd8776c3b0e1da50b4a516066ffe5180bcc0c5aa42d2959818ad182e4c3b2615b3111454606ad021e6d05279c80447fe0a050feb876945ad95681a540876942d2a720111bf8293ad5031dd90efc52a06130e1d870b6d8776c15b609bb2200572063f261f890b5d87aec137616db04ed8776c2ece1ee70ec3826942d2a7f0104728bc42fe031f930b4a87e9411ca1d6504198323c183a7d0104f98266c10b615a305c98750c12c61eb2be80c5e4c2e56095b052285f8c3aa555018bc98304c4626085b04f985cac12b6205d0522544063b8a0c8f0eec8c0843aca32410eed85eec2c0e1d87061485a542c1223890f688f092e4031fa50eb28c15c191d420184d28c4faf803081d0eb888052d8037401141f92002e8030ac9138e89ffc88031f8904248dffc2ae21540a400ce2c43bb615db04dd87e2410922a411bffc24245bbd27ff84dd8776c56a239c1163748ffe3f26223f05648d3fc3b5a271d197f85aec137616db0eed85d9c3b0e2b5117008adfa65ff1f890424855c455be15409a7fc99fc5c0217670b6d85aec5efe3f7f8eb8821225eff1e6d05b68293c66be178e95bfc5aa4183a363091bfc7e4c3cda203d0aa0855c4109238830b5d8ca84183a16db0f4e8f8b24cff1d7104d28c4fc657e27bf05788e1fc2d2a20af0ec34e1fe3f4a1d6506478ab74188a1e6d116f4defe10b6231293dfc7e4c687e15890eed85aec3d76167b0ec38239c2db609db0b4a8781c11ca1d65041982414183a24550f544cafe11ba3ddf0ac485aec3d7609bb0b6d8276c3bb60a3b0f0382a9c2e0e1d870b4a87594120a158505c282df42d7a253f84da828e42ba20c60989fc7714191e1d650b4a8761c3bb609bb1f2082db4433d223f941f8a77a787f1f3b0bdd8c732687f15db04dd8cc4c2a81283f970085d9c15ce16db041d85aec10f60c2904d489d5c3b5a2ad69eefc342473bd2ddf8647834243b8a39df98ef8293a53bf20af1f6f4c77e15e20909172b4fb7e2f760c290fb28f85a4dbf16950ad2820ca55bf0d09116b4cb7e713e3a9e916fc293c2e56220911894d37e2b3a1d72926fc5e4c106a0c750bd5821ac13e617f304ad8766c3aa617c304d14cd7e3e2a0c95170085d9c3ece08e7057385b6c13b61ddb041d82cec2d760a070aed821ec6a3e1fd70ba68e17c185209a912ab4e17e1592219f18738268c138627c30aa08ae7c3ae2158895cfc5e842b421ff891cfcb67c2f221ea896cfc23743e521571044682f542efa1e7890cfc7714191e1d711fb2824242b113a9f8bc982e4c768e0a5b0ad185fcc12661eab068a4e27e18921ee5043482e4c768e0c5b052d8568c3be617f30fa187c2c3d161f1105184d47e3e6208b10fa8833445869311f8f878eebc73de2e010bb382b9c2db6083b059d85aec10f637ef05b685e3c2e9a1d4d0feb8213c3e6208d11b424dfbe3f123def04244efbe3e6208b10ad082f042a813def8eb8830a4135232d713ab4e7be71de09a90b3289bbc54dd3eef85e282d8c194a1f049377c2db42f1e174d0feb893dc13e6082b183b89b64608138ef862485e4c54de1dad05b685e3c2e9a094d0feb893dc13e6088b0b25820ac12b60cc91f578b9e457321d530b7287b943e461eed15664e9be7d5e1d529537ce1bc3ae2378d1c418b1be3fae081d05a68213a70df38b10eed8576c13763e4118ab830a43d4a3f029dd7c312473ae22b713fb8863c17a22eaf04cd827cc2c960cc905148a2ba7d5f1fc314884babe134615a310508270c3a86344f1167827cc3e36085b18978dcbc515f0c290bdd882be3bb63f2f8f52876644081372f862485e4c14520cc90aa58302c16b6) (ReplayFast.packedGroup 6 0x4b08b2c4c7e4c18521dbb05dd87eec2db609db0bed824ec17f609870b1382c9c3d8e1dfb0ba385d743d4a28710b4a833d4123a0cb3214498a2617821f90a144c29e43cf209b904fc820843df215413244c7e84189944898fc999c2418521dbb043d85b6c10760987059382b9c2eba0b5d0f5282fb45ba157099fab830a2ce1315db04dd87e2410920a091d9052c262ad21e091f1d8951ac61358710ea950c263b4a4509053c85fec13b61ebb0b939942664420848a284c7ca4155208490bae89b4413757109861082c32a2130bbf0fdf9782282133bef0fc45f8263cd20c28af04c2b34ece215cf33045d826136a162306265982614be7a08a304c7ca4b8a17a09a2048b8042ece08e7057385b6c3bb6083b059d8576c10f61f3104588920c2d222f00a204d8fc42d2208b1059d85cec117616db04ed85f6c3df61767053d85fec3f4e0b87045385a5442026bf0adf8c75c43d516bf18fc991bc4106609b91a2158fc63f264cf1357887cc41162248304c8907c4106669f10b4a976c4130d69f18fc9875a42ae60c2933c8876ea83e31767057385b6c10760987043d85a543ad20c28a378c7e4cea623fd131585abc63f260b3b045d85b6c2fb61dbb0bb382e1ce6420c28a678c23743f260d2305a99f5c44c4a4771059d85b6c3b760b470b638319c18520cf531608767415a20a4d2b60821328ee31f311241898e2b6e30d03055c9d6c419720b990f98876842a817d71857a935c2bae316db059d8efba9ae31f9305ef892c411622cd13c4882cec117616db0bed876ec170e0c290b4a8767419ca4e7191a287572ece30c95058a8573c14be0ba50ed287e4cf0e208b1059d85b6c3b7617670614820cc173a447105688818c61c5447184bc904c2f0e309913bd8561c63e8615a2b438cde343f1208a91df787e4c117626310bed85acc4fe14fb1856185af2ef631f933c489b5441066159d0eae824742c4e1e270b6d8276c3b76173b1740576c62db66db1856d876ec5e0175b1846e82cec3e7616db0eed82b6c154e0cfb065c82ae42f320b990b5e830e42a816eb18aed833ec197256b1855c99ac617b25380a358c23c42ada378cad58c26542b2a0c74a558de344134572b184798ed1c2b4562b1b16085a545ada0b870fa885f6ccaa174b185938f504f86164b184ed87b6a89630b3b1a9095742b1631767057385b6c10760b3b0593821ec5d817f3184008329416c60b930ac987a0c11060c130f028fbbc110a1ec10acc5ccc63eba5d3105c98764c3ec62108ae98c7d7411060b03041e5d4c62ece08e7057385b6c3bb6083b059d8576c10f6351ea898c5b6c3ef62eaca098c23743f2616d10f9882cec117616db0bed8301c168e16c70bb38279c170e08a71700960c284630a2938e85f0c6164e08a70b6d85f6c3b7608bb1a8f590c619aa1ded06865e0c6164e175cac18c20cce06208552ce85c0c63f2608330ace823943c4659d10eae9b2842d2a1ff91f6498b44ae220cf50fa285aa45cb173d1bc689c74413e6099b042d82a8c17261d4304b192742aba31f93060e85accc5820c28ace8c56743c460a4ca4e8c5e94e14171d1862487d742f261f930b258206c12b608db0664820f43aa6096504d98778c18e60833068e830743ab962d1846e87c641132088f0b6887cc44fc60bf8aa68c7cec787e44d18f48822c2f1a31f5d0bc993d443aa6095b0ead827cc2fe6085b050d8d59c3b254f518fae85e4c2b8615b3041e9fa443b255b518bc9820ac12b61d530fe18799419f143518bcc85af2faa309d90bf1831cadaa308a728a885f6c11a26551845d87cc28aa30cfb35488776c15a22714a4a8c206c42124b90a8a8c2c9c114e16db0bed822ec3e6208b10568888d2aca35251175687dec19f616db0eed876ec3e763ee4a928c237498a217950fca89f32b8a30ca9193b822c298a3383d36485d1463b7e0bc52f485914614b617f3046587aacec216851855c832e42f823180a828cb3942f2560518ba1892c280a308b11d8a82cec121208d10b6d828ec692967918b6d8589c164e364cadc8c23741a465990a5c8c7d7411ba0d23040d85c6c107a35e1047e858d43bfa09590b9c832e42cfa59918b5e82e0c154e16db0ad35464615221e91191a50646178a1d92bf48c882410355e918fae85e4c3f0608430edf8757c11e61683047188562d5231f7b067d85b6c3bb60adb0edd87cec426e0c28b648cde3473821ddb13e08760417823b14bc48c5d9c11ce0ae70b6d8776c10760b3b0aed821ecbe231f31109b8da029e231e6d0ab688032ae2316d10fc99e4443e62169d059d822ec2db617db0b6385d9c13ce08a70b268b80410660b5d0f96823943ae579118fc985b443e620b3b0b6d8559c2ece09e706498b804106608e51a6f5d846189217930fff8289412920b4904f48c57294230c490bc9858943c096211862487ffc153a0ba905348345298231d653c085d04616c60a84aa08c758c17996411846e87c645f8978118b68877643ff232d906035c046189215a9188c58046189217930fff830943e4a1fe50b728754c154a16330652854cc1266592110ee94d84d9c208f5066494b84a3c216892b70820041892158104b88268418d249e18b96823343b9951e184009db842b020bf10b788233412e21dccbb70c7ffcadc37ae10be685d5463097ae1840087ffc198209c104068ba12a5c3080137d0820042b020d2134705b386122e1d97044b85c5c102e1d650ecc87764ef4168e18400831243ffe0d010490823d4199217110b3482274165a6b6104b887b345852080d0fa65ad86151217cd043a82782a6c3080105a685d34b2c20d01060087c4478ba08d504188c32412e217ccacb0c200418924a613330979842b021de105f0820c2bcc30801062482804199217a924305998610026fa1046a87b84191217cca530c200418926c6105008752411aa304512fc5b18610020c49066485604bf426061046685cb418d24861841885b04a0c30cc10be65818610021dcd04e082732bf43080137d0c5d04118217ccbbd0c5b449b82)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe30ea99cac4113a1d63060a87b9417ca1d330b3487bb4199175798400831243eba17930fff85ed42e42158105a085d043e822239041e82bf4186a16350f7e823d4119a1d930bfa85734a8221ee50af68754c149266a0a13cc573c177e1fbf305c87af412aa5eb90f3a95ee480f24138ac3cc28b4119968798f7982fcc13e617f304cd9dee280f336110bb082fcc68ce17f33bdccf6742b4557b98fae87ffc1686174304de966e4136e36110bb0833843de609f30ac582bac3bd669290514857b42f9a0d0504b8566e6c0a208b10f9d8776ceb620cfb2dc88766445115eb98fae85eac3f56086b04f9877cc2fe61ef30b258256c3e1616eb05f587a2c3b362bcd0ad18a2842e8609bd309c904e468ca1e31245c8b9b43e2148b98624834a43c5217ccb05cc7d74c4b21d433f1c820f410360a1b0f0d827cc2fe60c0b0b4585eac1296080b219c984e42ce943398400984e43cea3c6d052a855543c7e0bdf0ac087884194271391f3d826dae273368536a89ad62c2733611209cd4424136d7e39840087d7498720afd049a858d4a2321e3f0b4e970e42b0215550f3a8d844136e1e6d3e1cdb54416b95c398f799646417e54c39840087d742f264b5905ef9fb642cea17ab0fd5821aca23209f30ef985fcc2b860cfd0ee187bcc2c9608eb04f585fac12b616eb0f458754c18660a330f1999064136e34650b18878c48bb2155528305176610020c490fff8f1742b020a490f1487c84153a49e0bf6cc31243eba5d592884826dc2ec236111a3387bcc2be60bf304d1827cc3be617f3067e85c2c2d1617ab0af58252c18ea3465062a9c8a414521791040e833243e22088d051887d1c118e17a9063485b6c13b6172d0bb385c9c3c7e6b598f369dd0296b31f43052a831d4d3d25118a1acc5b6c3d222ea0aeacc20043bca2bcd0b918556c3ab651190ef985fcc18ea0c2b05f98315414aa15551b0882f7c2b0209b70f108248416420af90457904c4daa251910ff68f5e46eb16259840087d74bb321f730ef282854579a095b0aad8756c13e61df30bf985eac13361f2b05f98286c2d46083d04e182bf419fa3a790b7e9a7a42cea08af0aaa8d8442b0209b7069093044128a166eaeccc20043eba17930ad18266c2b361d9b04f9877cc2fe61ef305358206c2e36095b04b5821ac107a43191b08826dcbe320c75052a8555417be15810f1082c846d0a48990ea9830ccc8321dfd36a894644ee823b150f36859bc12261e3ea44cc26cc2b863b450efe879b414261e3eaf8cc20042f6a0935061a858d42b0208f50f1f82d042fea789136a8879b4ee820bdea18cc20047b0a2979049a8c8e29a331f5d05a1856f4137a1e752e7494462b23309f30bf98266c3ab64e18a88cc5eac10d609f30bf98256c3b364e1995e68268aec3308b1059d85cec117616db04ed85f6c3b761767053d8231c114e088d0eae85d743b3a1fcd100a830a2c8330bc32098822baf0332fe9255856066107a78d12c108206ae0330c493ff4887742fe24b20bff4c31243c0a08090642829242d4957e98fae85e4c3aa6792104f98206cbd42083d05c98c424514143e98fae8256c3ab609f30bf98266c10b60a1b1dd48568af3d323c11d3887e22d3d31f5d0bc982bf42b860c751d568754afdd3083d1c8485eaaddd31f5d0bc994ba4107a0c1b050d877cc2fe61f9b0ead82c4cd1d152e98fae82d0c137a32f90f49573a62f2617ab0635827cc3fe6095b0b2d8754c2b661e92b474c88a43d2548e98fae85e4c19ba0b4304de82cd43aa60be30f4953da63bbe0c4f04ef828bc9ad215aebdb4c770c2f866d68b5b4c20041346099b04f987bcc3ad61581049087a32dad37aa90ea9535a63aca6168bab4c7d743cea306d0b3a515a610021e753f3485b047e5a081ab8b4c20f42b861d52b0b4c7a943b324dc0bf34c20043eba1e750b3a8ac842d82083d0f1882bf4b4d3098b15bc8268a94d34da90bb0971a413e6164b1a32951a2b8d317ab04cd9e48456424ab0aa34c7d742f26081b2bd4879d410d60c6b0bf987fcc3b36165b04d18764c172615b3067e97a82af5308010fae88ee42d82083d0f1887a2c131617f30605821ac2f361675057e8268a9b531f5d0bc98999c68ce0b930ad18268c146609bd3c685c6a610b60a5b04f985fcc1036095b0ecd93aa6859209a2bb54c23743f261e430aa182fe2f5531f5d04ad8756c13e617f304cd8286c756142a985b987c546f862e010bb387d9c11ce0ce70b6d8276c3bb617db0b5d831ec17f61f870fa382aec140e1ec70aed85d1c2a825b290ab682dc410915b29b9948597414ba4328b994c7e244f820d09242450ca669221e6d0f1f8901c2b4609a30ea18270c473e0cf50ae882932d25372290ae78297c3f7e2e010bb38239c15ce16db0eed820ec2d7615db043d830a413523556b514c20f42b8609a2b914da1243cda156d0ae782c3c143e17bf062f876fc2bae09cf052f87efc136e1e3f050285d34c492085d39e488eb410360a1b0f0d827cc2fe60c0b0b458252c101620e125e4da084115d73c98fae823742f261f9310398ec1c480e274915e68568c13461d4304e1953241312159d0ece830a4177617bb043d8276c3bb6083b0b1d85a9c15ce083306198754c2b86083d0f5e85af44a7e343ea164c7d742f2617c30ee18754c5142083caa64da3242ad21f6505b490d042b1168c98fae85e4c3f260c290edd82eec2f761fbb043d85b6c13b61ddb0bed820ec2d760b0704c387e1c3e8e0abb050387b1c120e1747057385624d4920b1504728759410661f090482830cc2ba21d810bd087e843aa60bf906268570c19ea083d0f5e82f54111a1db90ac25a9263f26169505d28b2c2a4931759041e58926e89228aea124c340cf8930ab9065c82e642f421540ba24c26a47c7627490fb28951af0931dbb2c24cc55c18516849852f9be2290931e3f0f848ec1c480e2b9f15e68270c13456f89a3c487b3c716257898eed833ec5d594789862f87efc136e38b1050285d343bb615db04dd87e241092448932c4826a412d2) (ReplayFast.packedGroup 6 0x7c350ad18266c2b361d9b04f9877cc2fe6164b05a5829ac11d617eb040d85c6c12b608db04b585bac17d60d1b0fad821acf9f17c35a61a85f0cfda96c358fa18754a986b511904d191a5418ea099b0b7a827cc14d61f74a41ac20043eba17b5051a820d4e3aa51192e1c8268c2b02099b0acd85d0413e61df30b2582d2c14d608eb0bf58206c2e36095b046d825ac2dd60beb068d87d6c119a083d3e7c826f4179971d58be19db546c2215373f6ad3b54bdab1dc5376ac90b43d5d4ed5a1f495fa2edab17930f7982fccd0f209f30bf99e01495ab1d5b0ea95cb5681aa17c3366a820d4c9aa70d5343c5b3563eba3d850b3a93464fdd164d58400828d4106a1581386a8555452f170d5b774982143b8a57e8a06ac20043eba51192e1c8268c3cea167504cd828d413e61581040d87554107973558fae85e4cce2a17830fc18210c18860a430fa7826fc13ba1dbf0b51823cc1336159b0ecd85e6c13e61df30bf98302c3de6088b0b2587b2c1056162b0b95876ac12d61dcb04358296c131674512e2a5f156f0aa0800ae2ac20042c0a65950f3a859d4eb2a48553c2acd19468ce16c10f185215610020cb735ca91e54df2a0ca10f50823e2df2b08010ac08ae642b82394104ec51e563b8a2313043293652d72b0d2f209885694c5621fa50eb287ebc3b8a231326cac8e44166975958400828d4647165958400897746c220cb7354a91a542f6a1721041a85604107e0b410f3685fd43dbe1ea504c88efc28d2b0801063a82304d6d16a95b6a89a2541a5e41310b68856943e6262b1059d875942db61faf0edd88c4caba250a1041f5a25610025f15063a823042b0209210590823e2be2b08010b9082cd45732231304ec59c5610021f5d0bc9909e411e675f90ea197214d82a095b0ead827cc2fe617ab057587c6c1336085b05f9833ac143609a3350a820f487d215bd04de8771418ea1e930b90961e42b661581297485d04402d6a158fae85e4c19ba0afd067e87a4c14664b5904615b0563eba5125066e96394feca4fa5040087d742f2659e5057e85bf419fa15c30ea9828cc3d26085b0b2d827cc3fe61ef30b1585cac18d636110b02831d4106e1eb7055b830dc118261690ac087e943aca0d210aa2828dab3cb1f5d288c970e41346361104cd8766c106e1eb7055b830dc13e617f30b8d8296ca5ca1efd0ec9877149ad20a36a972c200418ea08c10ac08788416421dfd0ff18204c2e6e5845056488dfab1cb7f6527d29e994111e16d10f9895e243e757f658400831243eba179305e29e064f24221992c908214c146609f312ee8ed1c1726164b0b1585cac13460c5b0b2d82bf42dfa0cfd0ef987fcc2d960d2b0635831d4118215810acc834847dde74110f02859c4128a0c6506645e99610021f5d0bc993e94e34a08130ee29e064f24221990ec98214c13e6165b1da3858ac2e561ff304d18581418d60afd0b7e8791418ea0d210460856029f4b0bc304d18266c2b361d9b04f9877cc2fe617cb04158226c14b643a58fae85e4c2d7245a505198230ccc4215fd25ac516963eba1e9305c9827f43dca1f78b8d2c5e4c8d4a09c30ae18754c18661f433f4290614826222c10ee751a96a2325c3904d18266c2b3609f30ef9823ac2e3616eb046e87e4cf14a5f250f2182cbc9822086ebc52c20042f6a17210b1a85604119a17410ae682bb4fd895f25840085e4c18ea08c10ac082c843bfa1de30ff18754c119a0a330f199fa143b9a4f110bd88de32da4b0801061a8770ca23209a3063a8266c118209f335b4829ac74215125840087d74c84a51192e1c8268c1336159b0ecd827cc3be617f304758206c2dd60a5b041e856f4137a0c750f4985c84b0f215810ba082f32c84b0801062487d742f261fff04e19bb1412aa0b430ba1826f43aa65ce90ad987ecc3f860c750f4985c8410b60c5b052d827cc3be617f30f7985bac17d61eab1b08856042e8217cd0576857b4145216290594834543b8a758531689fb169e225ec5b6a885d72dd8b08010fae85e4c107a081b060d8286c3c3609f30ef985fcc181617ab0f3582bac3e36085b0ba5830ac17560b6b0af585a6c12961fcb0b358202c6c2241450bda85c842b020b410ba09c5143aa678d11d3c8230c2f8615b30bd98771411ea0b350f4982fd42d9a0d2d05789a514106e1eb7055b828dc9ad20c36b4a2de7a4c5a24f10b8a2c5e4c14661e330be65051610020c490bc9831d418aa08c1052a856043eea1e21049083484164240450ea99e3442b661fb30bd9830543b8a172d0b3483324145270052c22c20dc3d6e0ab70b9b828dc3cda2fa4a022c31242f2608530619828ccf00a79210f4985ae446261ee50af185de418464f690b4685c741a3a0cc905149e614eb0b08370f5b82adcd0420c36bcc2d0614a30a088f175688144787d51859b429fa14ed0941859e988f542fd0b1f2f0537875943d4a62b0bb42c7e4c10665a85047285d943b9d5a85b650875cc2db615e7059d8276c11621edb1642572169a326c85b04299c12990b1f5d0bc982bf419fa15c30b3a8754c18d60a330ff98596c3d25608584ad8756c13e617f30bd58266c14365705bab48268ace0b1f5d0bc99b4142cea17ab06359446413e61ff3040d8596c81f2083cb682c20043eba6905049a82bf4a2325c39191c879d2d20b08010fae820f410360c1b050d8786c13e61df30bf98302c2d1617ab04cd8216c2e96094b0405879d478da09a3062a829542aaa15810f1085a84194273f938029e0162f2608533c9087714ddd17005862485e4cf1a21d53060a87b943b8a09b30ad985ecc3d26166904b1833241452641116d25cfe64ace0c150ee2858c43d6e0ab70b9b8d514146d75f98fae9a1e42b46099b0acd8766c13e61df30bf98592c16960a6b047585fac1036171b04ad8236c12d616eb05f58346c3eb6086b052d9f3e43cea43191b045f3e610021f5d0bc99d5e418ea0a550aaa825543eea1581041e824841a420b2127bc903e62b860cfd0ea99bde63ac61e92a7bcc31242f261fff0efe9ada43bc6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x155b0ead877cc2fe615eb050d820f415fa5b9d859695672d73b179332ce8754ae73b1f5d0bc98570c2f66083d060d877cc2bd60d2d2aced32743ded659d8fa182bdcd93a1f5d0575827cc13d6081b041e82bf4165a789caf4eda2743ded6e9d866a87dc42aea1fa10aa059a763eba1793067e856cc107a081b050d827cc2fe60aeb0ead9f472b93b4d1d05875b276ba3a1792a64ec5a748939749d8aa287b943c89649d8b6d85aea893b7aa1344e5e2763dee70c1344ec5a74528a0d090f0488dfc1851409d848982cb2fe3b169d3e1c57c7614aa0c74b78ed62c4daa27740bb8ec5e4c10b60c5b052d827cc3be617f304ad85bac3b3609a30ae19f4763aa65d1d8f19828cc3b994d1d8bc994db4c5da791d30569e062f23b1793060a87b943f8a1dc50be2831dc883a085b062d8296c2cb671a904f9877cc2fe61ff304458256c3e161e8b0ecd82c2c13464c8505e18570c2dc20b510ea98e5dc1461441d8bc99bbb414660a933cf68754c2b86511904d18266c2b361d9b04f9877cc2fe61ecb0535875ac13d617eb040d85c6c11b616eb0685831cccbda167525ac85b843eea7facb2f6c7ffc2c6a46a0bcf6c7d7412b6155b04f9877cc133615eb04d182bf4165a63acb776c7d742f261e93067e8778c1346099b0acd827cc3be6095b0b7593db2c5db1f5d0bc9820f410360c1b050d827cc3be617f305758266c10b615eb0ead8268ca6ea1dc5063b95db43d2615b327b6c754c3c661dccabb6c5e4c14660a930ea985ecc1a5a63aca5b6d3b5410a65c2ca9b6c7d742b46099b0acd8766c13e61df30bf987b2c14d61d6b04f585fac1036171b04ad8236c2dd60d0b04358296c107a78ad0f7287f143b8a17c5063b971b498da0bd70b708f6142c6a1ef70f368d702b8db0c750b1a98eb298db1f5d0bc987ffc14aa1f753fd682bf43dfa1635061a87a4c193a1d6318cc5feb62f261fff29d68758c15261d5305968570c3bfa0c730b6c832742aa21e8ca9d6c805cc75b35450f7b50eb6ab5a15a30acd877cc2dd609551d22556b63a861ea50ecc8fcbcb35b1ddb0afd87fec3b0e08790b4a8759413717ead8bc99e2b49daa08532e1688ee4449246ad8bc98216c14b6165b38d4827cc2fe61ff30ed5827ac3b360c6b04d1831d42f6615b3069682cd2f15b1f5d0bc983374f03208533958982b614661e3305c98316c3be616eb0ee65dcb63eba1f9322e6824941a4a0b250b9285a5c2b1e1d6f05f785fbc183e161f0b4a823cc130e15870ec385b6c13b61ddb044382a9c2ff60cfb3616978b419ba682caf16c5e4c9daa08532e168b1143eba1d43268c85d0c137a08ef05c99c6a414f2717504c8878dab85b58190fae5b0b611ba1dc53ae682abc2d7a3f65041c824241189682d846e85e4c11fa16bd3ae688664f03208533c90827cc2c9672b10ea187d0c146608ef05c98596c14f21ff304c8831ac3c6e34651b08915a49b5175cd8ee282abc430a3f64a2e6c200418921f5d397a8778417c217e10ff08245c3b2e17570fab85b5c14020d010f24875242bae08f32ec683374b19a15a304cd8766c13e617f3052d9e3343dca1dc51e3c9da34112d78cd9f049e062b19b564d306698214990a5a6906185833615c20ce123a6830543dca1dc505188225cc09a168aa3a6c7d742f2678190429828ccf2420b9304f98296c1716172b040d8256c2fe61e8b0ecd828c4134630110af285bf419fa2ba70b2b830242d3a1e6d04a28a51416120896ab26c5e4c102e7f8d22269e06410a60c3305199e484172609f3052d8206c12b617f30ecd8c04482621716a226c7b943f8a1dc50be285b84112e1e0b3026c27cc78f2768cbfc6c7d74c10a4c85288c8268c3cea16750ecd829543dfa17f3062b8296cf1226d510ec992bd4ee815d8d8fae91a34ad1a083d040d8306c13e61df304cd8272c185609a329ba87b943b8a17c5044b827642ef2768da6b485c5aad1b4d1904aa8a5e28d1b1f5d3b86896b42b46099b0ecd827cc2fe61dab0eb58206c1a16086b052d820f4911a0c150fe285f14146216e0a446c5e4c47724ed50ec9831d42b660be30ed9826341669770d8fae8750c801a0ae106709b434107a081b04f985a2c13360a3104d183054a6e96d0d8fae856f4168609bd2e069e83414620c15276a82e4c74d2085b052d8596c13e617f30ff9876ac3b360c6b063a8ae9c16697a0d8b4587a2c13e617f30ed58256c10d60a5b2474831d2b81b179338d48937c3d260b93060a87714146252e90b4585f0c3b6609f30eb582632801b081725fa85d0c18ae0991045882cec117616db0bed85d9c114e55f4a5fac7d74107a081b04f98782c133609a329ba87f142f8a16e0aafac7e4c3d7a1743062b9dd04132208b10b9d8276c2ff60847046392bd49daa09b3041987fb4174a76190446879e414420bd4a57ac77149e2172f5846e9cd542f2a1f95042a8567c3b3e085f0b1e874f414be08f32c5a9d1d4e4ea5eb50ea19c5d42a6e57750ba182c7c696208b114ac85c32aeeb1f5d041e8206c13e6099b04d198dd43b8a5375bc909e342c6eb56510f5750dd610021f5d0f79857cc17e6080b173d827cc3be617f3060585c8410b67a74b8bac7d746c221e610bb0857cc17e6080b173d8999c3be617f306059e9d617561d5b0f0d923a410797275b13a8750cb90962758fae8568c52f2099b04f98206c6c1174758fae83374d0ea5875343c90c62b0eb1d4336425a1d63eba5eb53fb29eed49b6a0afd0afe858d43dfa09a317628771443ba71211da35eed63eba17930f7982fccb87209f30bf9833f42b86085b0ead9a3a29b6b36110a9b8bd343d5e1dc525ac9e064163e0c331a5887a94116226cd040e9abc2bd6b68790ad18266c2b361d9b04f9877cc2fe6164b05a5829ac11d617eb040d85c6c12b608db04b585bac17d60d1b0fad821ac14b67cf8ac5adc6a4ea6a1dc3061a94464b87209a30b3a8266c2b366d2504f9877cc2c960b4b0535823ac2fd6081b0b8d8256c11b6096b0b7582fac1a361f5b3e7c5d4d6e5aa4835173d8d8442a6e) (ReplayFast.packedGroup 6 0x1706a9b1d358c3fc6163f058487e245c4a0ac4a6b1c7d742f26083d040d827cc13363e410ad18268c3bb61d430ad985eec3ff61d530fa18777c3b324da30f3c82c1c2e0e17910b6d8276c18520adb0f5d8c55a84c71f5d046e87e4c3ffe45a3055e8598c2ba616bf2ad199e8c107a081b04f98266c2b461d430fdf9280c14de3e410ecc87a94b35967a38fdf9280c3fc60a6f0b1f82c243f1216bb0b6d87f1c2d3a1eacaed1c276c2e0e4da38ecc87a943b0955a385b6946f43ebd45a38fff93f0cd44641a3048b8753c16da73550fc75068e3ffe78bd38918755c3d7e1f5d0bc987ffc940617af2691833f43dfa1fe30ef18268ca2321fdf0ea98266c2b361d9b04b6830cc13e61df30bf99d2f42abe164b05a585f2c10560a6b047585fac1036171b046d825ac2dd60beb068d8226c3eb60a5b045b859d4f9f243a5049787a948de14d238fae85e4c3f26083d040d827cc133609a30ad99988ae24717930fc982db43cda558328de9280c135e1e5f05f19988e3aa60c330f529b60c7e5d6a238fae85e4c3ffe095704a7824fc16da1e6d04af85f7c3e7e0be30ff18754c107a081b1039827cc3e6e099b0ad187d0c15be3f2f37e1c264478c94fc38fc987ffcfb861f6d04768253c127e155d0f938776c87863e4105d750f0e94061f3ebee1d670ccb860a8f25018573aeb870833289885d9acb872ead19209e70e134a2e2cace1c23743ffe50430eab87afcf17a4a030bd79430c3f1216bb04dd856ec2db61ddb0bed876ec110e0aa70bb38761c15f648c33661823f4d7796cc3846e9450c18520b65056287b142d2a1685041c9eb0291871fff3da18557aa1871fff0b0482c243fbe1fe31f208776c2f761d8704739450c18517b43840087e242d761ebb04dd85b6c13b61ddb056d876ec154e1767061d8761ce0860c2928a199af4b48615810ab88c22aa2871f5d0bc987e4c107a081b04f98266c134a09a30b4a856cc2eca533cad21c20043eba08dd0fff823f419fa1efd335e85af4a2320c753a5e8560418aa08b70f10888d42a820c590b105c10e16ca2feaa821c7d742f267203041e8206c13e6099b0ad18268c138615b322c19560c940665830bc987e4c3aa60c330f528f904db071ddb0ec38239c50295583a8de8237acb07772d04d75160e2f261f932a4187e242d761ebb04dd85b6c13b61ddb0edd8781c2ece09e70b838761cba061d530619820ccf4067c830bb2830a4173a7b3cbe41c7e4ce90608330bb28eb92e9070c1d15a85520e2f2659032b819280cd87a1d53305e830cc17be70c10eb8830a412d2156936508c24416b957038bc98754c18661f4336819740c3b7617bb0b6d8776c3ef616a72f015740e3ae25708b681c576c3bb617bb3bbe856bc3ae22a7106145640e109216bb0add85b6c2fb60adb055382becbc0708dd31de85af445121583065c85e844e597a0384829680e3d4a1d990ac25280e3b8a503cb901c23742f261f93047e946f499fa161304898204c3aa608df0f1f830cc9bfa1e09068495bf49c7a0849041985aec3d7609bb0f4e85b6c13b61ddb056d876ec154e0c3b0f9385504185216bd0aae831642baa0aa90b10537f611ba1f930fc485aec2b7616db0bed82b6c3f8e0aa70bb382bec2d7a08330ec19cef4157276fd862c85502adfb1f930f0483424ccfa4e3d0aa0820cc15b615db0f4e85b6c3bb60b270bdd941f299fb179328de995f411be166f2dbe821243f120b090b04878fc14261d5306199ddf43bb6667d13e05ddf63f2617bb0ec38239cc0fa0832adbec23742d7615bb0b6d85f6c15b60aa7057d85af43b060ab9065c831646301657d846e85e4c3fc61de30ea9830ccfb7a6fbd3f3e9def43f117e7da13e969f43b5e09090b0485504ccfb08210ab88cbc4ed815a7db39e834242f7615410eed989f6104276c0a13ec7e4c15b615db0b6d8776c130e0b270bdd8239c1066607d0ed787a743c12507d928e85572c0fb16090bb2830a411521694b7dec2374109277bd8b5d856ec2db617db055382becd77b63bd0b5e52ef62f8a5c3cb9dec7a74156a15acb1dec760c10b20ab8bedec7e4c135e1e5f058487e242d7609bb0b6d8776c2ece1f27041987a7416b951bd8eda9dcb2c37b1ddb0aed8efbafd7b1f930ec387c9c11ce16951ae885572cd7b08010fae833f43dfa5119063a823042ce952bd842499cf43f1142bd861487c242ae20abb325885502e97b1fff0eab8557c6c221674bc5ec7d7410165c390605833f451d950bd8b049f0f2c17b1f5d0bc9978f412261d53041e87d0cae7b3ce5040d59cf61a12623ca39ec75c418517b3d8bc987e4c138615b30eb994cf65e221d52b19ec7e4c10921f890fb8855c4185209690ab485a542aba793d8b5982472b27b1f5d04ad8756c13e617f304cd8286c6ace09a2af1ec784c2c266c3ca71ec5d9c11ce0ae70b6d8776c107616bb0aed821ec10921f89311ec55043c127c3d8ab8830a2b87b265d0a9c5b0f63eba1793041e960f4103615b32c105e0f62ca21e8cac1ec7d74107a0d131a7c8306aa07b081333ae580f62ca20a5106115ff7615b615db0b6d8776c2d7617bb042487e2416e21e0906145af761a220bf4a5eec20042ec216750f3a82a342d820c30aeeec200418921fff055885ac43d6209b10ba4876dc2bee0bf704078783c2c020b010b2485524b93a08f705b685e4c3ffe5b5d170082c3c2ece08e7057385b6c3bb6083b0b5d821ec3f127f5d33ae9e064deba08533c908764c13e671a904f585fac153a0d2d2f4e5fd763b8a3e41063b5bd7610261fe3063b82c243ded675da5b685e4a8ebb1fe305f193b52b6bb1f5d262e8268c13361d9b04f985fcc2e5609eb040d8256c14b6083d212e92974ab3a1f5d0bc982cb41a5a1fd50afe8347410e60b5d1950855143e4e0849063b8776c128e27c10610855d294bb1793312e8754aa4bb1ddb1c5858976def20b0ea12ed56743fc60b0eae2ec5b6c154d6c5d8f74828c298bb1f5d282e8568c133609f304f58206c107a0afd067e96e72a0bb1f5d334e9ce74d73a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae50b8985af42aea0a7d05ba5fb2e11ba1d650ae88224c3c060c60ab65c342416121541056d87b6c2db609db0fbd87a1c3ace0ae533258224ab99717fd0eba5b32e3f267b4b0fc485aec137616db0eed82b6c2ece1f270aa0820cc91161fff0f5f87ffcce96488b31c55dd2e71920ae3061659d2e156a0acd3f455ed2e11ba1f930fff8342416121541271e82b6c3db608330b6d8276c2d761f7b059385b9c3d0e08490572832a4565a1ebf04368557ccc9616bd0ec182ae42afa0b7d0f595992e2fb22220a325c5efc10da175ead25c287c10da0b6ea525c76fc10da1d5ea925c7e4c3ce65c4aa125c261c78421d86ae25c7e4cc0961f890b5d826ec2db61ddb056d87f1c3b0e15410b4a855cc7cf1604b8fff834242a820adb3fee85b6c871616bb0593822b410920ca90aae87afc10da17350aaf58e2e10da155ea1c5c7e4cfd1616db0b5d8261c3f1216950684855cc2a82598b8f6d82f6cffba09db0bed8209c178e3b2cbf45c2b6c2b8e1fc70aa0833341a1209acb345c2a9c2d4e1ea70b6d8776c107616bb0bdd87f6ca579428b8fae85e4c2e56095b046d825143aa616fd06395122e733a1f5cbc45cd0242b45588b8eed89f02d1170b1d21695222e183a2b2cb845c31242f26164b0ed5827ac12b608db06648754c18ca1f1d063985cb42f861d34b585c2f6c15f61541061c832e2c6171f5d0eee8757c742e0cb6b685c7e4c2ae609730b265542e2f260bf32e1c85fcc2f864ad4b485c5f6c2a8e0b74b885c7ffc3ae208490b5d87aec137615bb0b6d8276c3bb617db056d87bec3c0e16c70ae387f1c1a4e0aa70bb3829ec2ff617070f3387b9c3e761d87057d8551c2d2a1fa531f998ecc3b8a73d30bd787594b8415ff3840087d7412320d19058c8785c2b6e168f05a7878042e021edd21008c47ac7e708010fae87ffc83e60919068c82c643c2e15b70b478553c169e0ccf0f0085c043dba574104e7507ce11ba1f930fff98ecce7a608bf055f82fdc3dde0a9f30399cdcc82666d330aaf85b7cdee61ea90ec885504116a0b750aba83354181a0ad5066685af417fa17fd0fc6831342ae61f9d0ad0826b2dee708dd0fc987874143a08330bb282414170a158505be8278ae6e71f5d0fc987ffcd3665a730419830cc97a60cdd11dc93b54bce66c730f0e822cc125e16df0fc285d8c2e860a992828579ce3ffe1ea930508784413e60a6b23d985e442dbd5a738fff826cc2eca08e5276a85ebc125e0813066c88772d8e71f9304728759410660905045982e12f0e708dd0fc98348c14f21fb906598ee0ac0e71fff040282814125e08b70b4887664946557b38b488205acf6757050ad151ece10020c490ba19f6cc3fc208f538d488922c7671fff39e987afafb6715a30bfa885e42b354db39b089d5a2eb671f5d0bc98206c12b608db1c8c820f2d3671f930fff822fc157e0bf70f7782a7ca56608050502824bc116e08e50b48824c410661ea90f7c832cc14f152b38fae87e4c3ffe7b33042d8296c13e617f3040d8766c2b4609a33799833742e864ed50b6f826cc2f2208330f0e87aa2de671f930fff92f4c6bc20c331fe8824baf6670b930ec987d8c99a54b33842d8296c13e617f30b2587aac68ca0d14b699c7ffc169a08b7045887cc411a22234bc99c7ffc100a0a0504978d47c116d51338bc8828743d5141338fff875342e9a16df2268822daec671ddb2519558ceee5a1e5f0b2f8c39c55615a338f2f85d342e6d4a338f9d87fec3b0e09310fdc87be42d295c338fde82a1416361ff30595550ce134642d3157c8266af0677b690bc9560cec422172cb419d61243f261dbb043d85b6c10760b27057382d742eba159d119855f4eeba6169539e98fdfaf7a71d831a4256f4e3b8a3e4132c152f4ef032675cb9e9c7e4c2d7609bb195085b6c3bb615730bb39d102eba71d870bc38776c107609bb065399422d3a708a90b548e20ae3a709bb18ab5474e3f261d8704739cc82fda709a3288c970e468ce76d39b08883b2ada71d9d05ae82c9c3e4e16db0eed85b1c13760a4d0f3487e2285a709a3063988f3413356cd3856d9e12299a708dd0fc987ffc2bc6593d36a9822f42c86154305e987d5c197e78bd27a9821bc94060bbea7a9c2114b6a657538f528f9043bb61ffb38a056d4e16da1e6d0ab682d7c177e75f933828d8446d1a0ab6b6a9d098c3e2a0c9529719e54acaa708493c4987e22f2a71fff3c5e9f94c129e093f351187cfc94062e64bf29c23743ffe52530f8c832643a9e2e010ae787d9c940609db05478321c19895253ac499214c84a72e010bb38239c15ce16db0eed820ec2d7615db043d9614e10923157239e5214e3eba17930fff87afc940617af22c9820f4103609f304cd8f9042b4609a30eed8750c2b6615fb0ffd8754c3e8616df0ecc879e410f2179104dc8c9045e114593846e85e4c3f261fff047e87f8c3bc61fdf0ea982c2418661f890b5d87aec2db609db056d8221c2b8e1fc7055385d9c2e0e1ec50b5e820cc2ce61ead0ad68333410c21ee3047888cb2f12750bd13e05624e3ffe75130f5f87d745c020b6d0f368575c3c7e08df3389820f440e64138b389c20043eba0cfd0f7e99af413465119063a8560468ce0a550f10826dc6d0a0bdeba89c7d7494067fe3067e87bf43fc61de304d194464133609f304159a84c5c020b6d0f3687d9c11ce1daf04ed8776c190e5ae2b509c20043ffe1d570fef85ebc12da155f3a5e99af418ea08b71da38560414aa1ee51b6c87884628a16df1fb2824bc3bb654d0bff1c7d742f261f930fff820f4ceba081b060a827cc2d16099b0ad18268c3a8615b30ea9830cc3e8646e30b6f85ebc7e5e1d990eed85eec2af61ffb0473879e410661e1104c885e442ce608b70614828c42c1208510fb451b8e5c0220af047356b8e95c609091fb252b8e3d8a1fd91a1f54b8e11ba17930fc987ffc157a0c630f318574c2dae16bf3c5e87efc94060a6f29b182db43cda1f5f0b1f9d7e417c61d432e428754c6c221f430f5b8777c13224da304589cd8e47c6) (ReplayFast.packedGroup 6 0x2e00b4fdc7d742f261d9305c9826f4bd4215b3065157bee2d7a6efb856a85dd29df71f5d046e97dec16e62e012eee82c3c2ece08e723e5833743d7a16db0eed87bdc2d761f7b0aed85a9cfeba08490b5e93b548eba23b91f108764c197246ad0ac1823dabef7777b0587823ccbbb9777b8f5e9c9ecb6f5677b8bd0832e28ef708230aa882be2b6f76d7b0eed905ec11ee437b047982c3a86f75d7b3f5682c3abaf77f5d05875b5ee2f761f2704738ad4416ba0aed303d82bdc2e860b550ae682bac6a5a16eaa0bdc23742bb60cfb04a385a9c2d7a34230ac182dd42d6a09030aa0828841171727ba03d823dc161e08f32a3d8776c128e7f5d22dd956eaa8f717bb0f938239c56a20b5d303d82bdc169a39c105eb581ee8d761f92a03dc75342e9a0af705eb93eeee9d6719abbddc30a414121540b3ddc5ad42a8147bb842487e2416e25beab5ddc5e4c3ffe0b2d0496876cc153943bb8ff1858d416595dbb86549b6ee2ad20c28a6ddc2d74103a2484aaddc5d8c95760b92a2ddc237418aa0b551a1182bdc2d7a51bb8fc982a9c2d4e16db0eed82c9c2f7608e715a882d748d77081d0ff68cb4418516abbaeb8876ea957732091d225caee16b21580a95dc5e4c2aa617570ffb8f9146e5a3d28a65dcf0a445d974bb8fae8764c17261fe31a545e2ee7812749cac5dc304c2b2568bb8f748c3242d1170bb846e820e43fb240bbbb7e85af2fe7708dd0fcc821649e776b0b0b5e5dcee71621ddb0aed826ecf2757b3bb40d958ec71621ddb0aed826ec10921f893c9d82c5412d2493b061485d34169a28710b2f5e4eed0661695153198c8292770b1504b4830a43b7628710b6d82cec77de4e3b8e9b87534166d563ba21d82c3c143e17bf04e78317ce87639970614876ec2f7616db0eed85aec2bb65c9aba1dd35acab06080525e4510ee11e675dabc1dc20043eba179304ca856543cde1e9f0f0f831d4a23217ab0435831ac13e617f30ff98256c3b36165b2cc052f6e199609ab3b0854f6e3f5e2313041f50f6e140a20e113338268c97ba0c22baedc20043eba1793218d9e36c2fba1fdd05d185e8c3f460953056b85d7c8c961e93042d8316c2cb609f30ef987fcc3de616eb06359936c2d6e719b0aef82954179a0c750f3a85c842e821580b26dc2814eda62666bc6dc20043eba609b33ad824641a320b190f0b85a3c169e1e010b8087b745eae5740b3add416c100a0a052a2d56d6e6c021738b5adc5e4c17261d93399882d8c86b70be3113c5f56e11c60b93042d8316c2cb609f30ef987fcc3de6162b0b95823ac10360d2b0b7582c2c18d60a85044287814f8b65a5b066f8233414aa0bccad2dc20046f5a0c130fa085604c4b70d21059082512f8b708010500834042cae16e11bd65516e71621ddb0aed826ec10921f893669975c4eb09505b840087d742f26469b264e935acab3609950aca87a7c3c3e171f063a8c39c2f560c6b0ad1827cc3fe6095b0b2d82e4c3b260a3337a05566e96d67e9b38608e2c418521ddb15389c74ae33738b13cf48de34401261bcbf4dd17343abe165f1873958cc2b46669b8fa192f4a8d370a970f37857bc16de5a4b264d8e2c4a9421ddb04dd9726e1092631b0fc45326e96d63c730b1b8e2c4f3d2378d0eed8576c13763bef116c9b34ac13708150ee293c6cee36671b065753c6ea20262eabb8dd1c6c2d5e671ba92e8f9028e37525d0aed826ec10921f892de9935acc6370d09152050c6e10020c490b4087a04156216b104d885d243e921ff70b0785804160216490aa4823dc10da561b040a877149a3a43ad063b5586efd5a0805341087edaf43739c11bc69e7a43bb615db04dd8efbcd0e20b3b15318f2c2d8371ef738b591d743b25541b846e833ec2d4e76c1332590d42d03738b10eed8576c13760c4704a385a9c16ce08490fc496facdbd66aeab3f5c2f7c169a09b6bdf5c5eb461cd5beb8fb899c242a820c290fd0876ec2aea16db04169e0c2dbd74c9d3860830a4caa6156904b48282454c60b5d0aa082c9c2e4e0bc106108a0242db609db1991855d4192608c70b868a2242b1a6ca0b575d89f495d708dd0aa087e84b2d562eb8f0b85a3c139e08f33fb55b3aef27a1f92a675cc20c3f2174eb8564903ac11e670eaa275c237410fa157d055c5a3ae6c222aaca475c7ffc3d7d70eb8fff87afcd3a657d2a075c7694fad57f6b84e7820043eba0919068c82c642b6e0b4f0f0085c043dba311ea5b5c293c3cbe0cef051f87bdca3797d6bb885979acafa6616aa6b5d95ac3c7e086d0f2f595aef2d60bad046f5e5ae3f5a2fc2acb5c2dd42aea0a7d0bea5c5ae161e17ad0f7b585ae3ffe1ebf0bd687f7abcd71fff334591f2cfe560d0905849ceac2d2a237f0f5f949acd556638aa935c7e4c2ae208490b5d87aec2b7616db04ed85f6c2d0e15c70fe3829ec2f8e1ee7057d8551caf560ae50f39855cc85560acd066696aaaaf571f930fff823941066638b2ed597f2c9c5573ab8ec39092c3bb6157104dd82122bb571fff3555855c4109216bb0f5d85b6c13b61e070b438571c3f8e0a7b0b8383334ed56092f0ac89b1cc3d5176ab8fc9825e415ca1e730ab996aae2e6a0aacb555d492ce7966ccab955c5e4c3aa63a793c1050aaea956524b0ab882124e7a61fff2055552ae3f261fff04199b32c2ae2084904dd8776c3e4e488b2055d8e2c3d7d7f2b8fc987e242d761ebb04dd856ec2db609db0eed85f6c2b8e1fc70ab3830ec3b0e1f27057d8551c2d2a7e2b3895984ac3f260b530ab99faf43d5a17ed06665c4ae3f261e733095d222c1065412baa1985e4afc571fff0f5f928acc7154e2b846e87e4c10666ccb0b0e87aa4ee9617c11422528ae8456173504d682b341999422b8fc9879cce7961571281585cd411ba582b0b5e85ff416e9582b846e857542c42167d0eba540ae2f8222890b9c85d1411255fcb846e85874ee9609d50b5e832d4b99547cb8bb3938f42db60d0925e5c5aec3f1173cbab6587e242d7615bb0b6d85f6c15b60a3b0b438559c2a8e1541055a82374fd96)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75f90ba199d743b8a0a6f26d18ce5470220b06ae6bc20143e5e16d10f989cd8c9b4564d78b1f9b5442d3a0aad04ae87f1c104e16db04ed82cec2c4e1edb109b824729eaf6457170085d9c11ce0ae70b6d8776c10760b3b0b5d8576c10f615413eabc22c43e6217510ad0830a43e521588b2abc20043f261f6d0476833b414aa0c750fea85c84982e1d410fa09695c3cda46970b68878bca8ae4a16bd2bce91410795a5784ae82c9c3e4e16db0eed82b6c2d8e09bb0aa08abc410994c57ab9382054f8cd54578ee28da32c8af772d34e382014102a1e6d3e33820043eba0a55063a85c84982e1f41334b92e5c2c6a083d040d827cc10b66b97918988032972f73410b175ce5e11ba17190f8c82264129e08cf0f67878f4167a75070eed85eec2c0e08e717009dcb4100a73070447830a43eca0cd10afc5ba5e3bae4e978fdf82efcad2f1f3f2f0459a5e2e8630b8a34bccde410997a97bb8382372b52f1f930414824941a4a0b250b928265c2aee158f0eb785fbc183e08d30f1b8586411ba161f04799f85c3b8a0aaf368b855b411e208490b5d87aec2b7616db04ed85f6c110e0aa70b8385614170a0b7d3f9d82ce4b7225d178bfe83312da2f41171f208776c3ff60867046e8348c3b3208790f6190f9c3cfa5da3047d5045e3cda2434bf0bc2004f8ce0a55063a85c8410020889260b87d04942e6a17b20b85f3a942f0805310b9485e2e86669ab10bc5e4ce562085325e985d8ca0a14c17840085b84713a1580b20bc5b443e620b3b0b9d85b6c13b60adb060385fec2bf25de72ff3c2f642a816fe7961487d843de60bf32ed3827cc2fe616553f5385c2c3cd6166b047a9259a87cf0d23227587b0abbcf0b99064887ee29bcf5ce70f0a82054143259e6a2f3c55b4e30d79e79d8282ceab3cf0a550f3a9f19c3bae1f3f0b0f826dc2e1e5108af73c7c9ca50d6ee78b4e85ab29dcf0a552e33879d2adcf1f930492834942d297ae78ffd9141c3b4a1691053c5cb9e3bb61ffaa973c200418921df11af45f39e73d21580ae73c20043eba50a737b38af3412b61d5b04f985fcc2f560a1b0f3a859d42caa1e553fb3c20f4126a1580b7b3d5c9c874d4f67840082814a14e361131b395c9ca0ce1e750b3a87954a6cf0ca10ac058d9e122a2bcd04ad82d6c13e60c0b0b4585eac2a961e310b3a82c441a222f90a4b3c31242e862a2112c8834a42e217e6784009a71c3cda1737052a831d42e4216353513985a43aca0a3714ee88c4cc3421ed8a133d0e9cf8cf6d270fae5719e10020c490bd5831ac13e61ff30f798592c189616890f448fdb442315067bed38d1942c96094b04f985fcc2f56099b050d99ecacf4f091515e68256c3ab609f30bf985a2c17e636110b1850e9e14aa1e74bed3d5e1c2c615da78fae87bcc17e6080b04f985fcc1816099b042d8756c3c361d933093820f2c34f550b05a19a1e2fd4f1f5d0bc983374f94e09f30bd58266c10b60b930ab1826f4177a0ca30f3a85f0cfd422c28be53c7bcc585258a70435831ac2fe61ff30ecd8596cd3f558a78400879d42cea1d5514e65429ed0f21f430bc982fcc89165c390bf98570c95a957278fae85e4c2f56086b288c827cc2fe6081b04ad8766c864f15a30ba187d0ce2d16d278bd5821ac18d609f30bf987fcc1036095b0ecd8596c3b2642273093c7d742f260cfd0ef19b0d419454e2784008b0a43cea16750b2a8795478721580b513c2004d6b67d5b042d879c46d114227b4fd820f2f84f0c35041e5709e10020c490fff8220419020a810af08778417c208c9050b8245c2d2e1d9704ab8755c3eae16d70500834043c921d493fa382014180a0a050f0a82794102a1717040b858642bae75c730c39271aeb8f1f972a0d8776c3e763c3f2bd9822c2d38f74eb221d5271e2f2674b1043685b4482621f31061982e94167662b10b6d875943b7608972ae8875741a3a169d0b2b88c4c1826085b04f987b2c12b608db0ea9831cc2b861ed9068288772d18f1f93041991c84174a1f653f83830a2fe8f0939050c9dd1c11e615d6bba3d2d1c3b5a7b4705b687e5af68f1db5237191732d68f2557061452d1ec48e1db533239b91cac8e2e010bb38239c15ce47cb0aeb85b6c3bb6083b0b2b87eb42d76087b32a98225c3b8a33e718738ae9adc8f08173c488b804ac8f74eb2b1d5991e948e081730c38575c2cda45cca523c982419c20c6d2bc35891e888e1f96a123cb8042ece08e73623c5b6c3bb61e472a23ddb04ff0e08dca223c2374a30e2e010bb38239c2db61ddb0f239db04ff0f417b0ec185df42ee94f878fa19901c3aa557878b4587a2c131625ad04f985fcc1816081b043585e6cae0943878fae85e4c3f8a6587041e833f42b867686b2c3c7d742f260cdd04de8308c2b660992b8c3dd01c10915187ba759a06ac30f789117005061e2eba7e87b03d82d72bd0f0b470b63833d4149976878ea9828cc132566878b6d87d1c2e197a878fae8d784107a09a30b1a8fac2a50f0b5d0ace87674d60e0c28ae43c568c13461f433c195d21e3f2609870bc385b6c107617670653820cc183a175ca843c20842a816087b85d832e2810f080b16145fc1e2d224a33049882e64a581770785ec85f648175670785e687a249e8216eaad83cfe74126d6b07a62087e4a960f46091bc65cc1e100a0a0504478bab4106e1da50b489d8cc19f575078691833ec174e36cca283c5eec2c0e0c290fb2833442ff17107a3e58b802a20f1fdb1ffa85af2820f08dd067d85a9c86a21738a703c241c3e0e09050ec25981e3a821580a303c54e4a49208010a9c8a914e57572078b259201c13e6174321205f01e2f86688aae03c5684c9116c078b029f7ea980f3f0306145d01ece120b7106145901e1316329d06058570c2f3609a2a403c7d742c96094b04f985fcc13360a1b35145bfee2b860a1321695dfee10021e3105188248416a17bfb95a085a52b7f7080106248579412ca0cc90ef082f8414617dfb853285912bbf74efb0402828143f6e0bd70444967ecf3f774eb3d9d567eeea62) (ReplayFast.packedGroup 6 0x170d0403820ec158d75ef86038281c2db609db059382eec3ece4186a4f7c78842a8256d31721587be2db609db056d876ec3d765852a777c200418920a1b0f0d85fcc1816094b04058332475421580a977c7ffcf9de64ef054f5f3be3ffe5d3111d687afce9df0b6d046f553bede821592b277c317c2d0665aebc77c5eec3e4e4dbb0bae523bea376656f3fb78776c128e7b6ebfb7c576c43f21ddb0bdd8239cc0f62b50b3b7c2374f7a67b6f846e85dd416ea0ad50b6a94dbecf7616bcb1b7da5bc1a3d436f8b2590c8413e67920b6b7c2d442af20b790ebc8a35acadf17bb0f938239cfd0e2b50b4b7d49bc126e7a6f0ed682db43cda156d0f0f8317c11e616832a2b9e0eaccdf0c5f0b41969baf4df4b073d0d569bea30e69c6b537c7f142d06783ab937cc39c2b45526fb3d7876b416da17930f0f879b418be171f047985a0cfb5e783b063a85eaca23209f32e74827ac12b60a930ea985ecc3c594faf8bc983454440a2908b3d7daebc8f5f71af3dd7c776cb75f09472a235aebe3c3e0c5f22d78787c19c216832b235f6be2dda1d633ad78cb94139975af8fa185bb43be965af85b68787a8b5f0c5f0b41821b4c55d69af8ecc879e2935f2a2d0fc95c6be3e4e388530d7dac1c716141af8b6d8776c3b766eaf84dd9179a9d5f08010624858c43c620d1105888e172b55f0c491b5088a443c6172af8eed94abe2f765ee6b157c20043eba1fff301787a54132a15950eca82e54172e1d770bbb82e3c3cde156f044f82a7c133e179f0480879d42f561fab0435831ac13e61df30bf987fcc2c9609eb04ad8762c12d616eb0f458766c2cb62bcd2497994be100a0a050fe7824dc2c327340a497c5e4c7b0a51190fa18270c3aa620a10bd9856cc3c5a171f0b4e930bc126e34650f18857d416226c2f062f906443f8a09710ae65b0bef0760c5ea617c586455ca5e870b6d82cec164e17310f0882fd415da1e6d04ae580be10021f5d0fff90b3c3c320919068c82c641a2e15b705db85a3c3d1e1d8f0f278553c2e9e0acf0f0085c043dba4ecf0feb828148b9d65cf8bd482d428b9f09cf047982864d39f46e33d675273e11ba1d99114482ae42e7216bd0eec831f49c0d4ecf8b0c91bdc139e66cfb9679861cf59f57410fe297fccd2814acfa96782372e59f08152ba054b3ee86e6eb70aa050b3e3ffe754f05fb87bbc919e16550f3a85eac13e6095b15e69315c3d7d48cf8fff9fd3c3c2a0815213387afafe9f5af704ad8af34ae4e1e750b3a87954fa9d474f856d8576c2db61ddb059385eeca50d534f8f9882b447179434f8ea192502fa9f08010fae87bcc10367f66baa7c31242f26093926fb82094184a0a250b12878943d2e167704bb8263c12de16ef0ef787fbc169216532787828143eba4f8f066e85d0c2caa6c4f1b089723c79ca1ef2b627c2004bc1e1e75048a85eac10d609f30bf987bcc15361e8b0ecd878c42c6216a30688980f42b014f8fbf47833843dd27b8f050a9163af71f080121d385eac10d60c6b04f985fcc3fe61ef30f458312c4c121e310b44834445609458facc787f14143d598f868a85aac3d5609f30bf987bcc10d64e26bf47c7d741432428f1b0887bcc101609f3060585eac13361e1b041e9723c13460afd2f8e50a3e991e6c8f2e47c23cc143d6c8fba878287a991f0a1523718287c3b8a0caf0f529a71c7e5e1e6d0eed833bc3b0e20730b4a9ea1c3aca0bcea787c58dc2c325df737078287c11e65e0f26879e2445c0269c70ab6879b444da550f0ee2880329a1f1fc53a87d0e9caa1f1f5d0bd5821ac18d609f30bf987fcc10361d9b0b2d820f4643209a2af07c59544af16e0f850f87d7411e64c0f161487f143de6080b04f98302c1336085b0f0d8568c13461d930ba18d59a981f700f0ee2832bcb01e156d3c07c79b46d19580fb4e38f904901f212d17005c03e3eba43f704f985cac10364bdb0ff982e6c2b4609a30ba18270c6fb2083d05e7833f42dfa4c110522832ba87ef1f4b0b559d842bbef080539a082f3a9bef080106249cddc19620ab10b58826c42c2e1db70f3b82ddc2bee080f0f078580416020889050c9a3dc140a4af6a37bcaf3412b65af784f985eac874d4af78fae977ec3cda0b0f0f7b8295411e64c57063a858d4f1ee083d317695cf2f1ef17433c458e912d1ef1f5d2efd82c3c3cda08f3262b87bdc14aa1e75063a85b842c6a1e0b0485827cc3be6081b0b759e95ae6ef4f6726f396a5cecee17d7055b87adc3e6e0c170a9b820dc136e08f3262b97adc1432617728bbd1b8ce5e961778402827942fca08151a4491b8cfccd76778b0c981dc3c8209410ad8876c42b920a0f0687856242d761ebb04dd856ec2db609db0eed85f6c3df60aa70bfd87cec15f61f310b68941de13725c36b03bd1edc16e608f30f0a95edc2f2e0c9f288455ede3bae1f3f39aa51ede159a46b6bddbc2cec3e7616db0eed876ec13767186b1dbd36dc876f16bd0bec82fe417fa0cb8a6dbc5e6489d60c78aadbc55b412ba0b270f938229cd36f16db0eed85f6c15b609bb045d9042410915eb78fe29bf9add6f0bd90fa89041c19720bfd0ffc51ade11ba0889309b85e543f2a1797064f8767c10be163d0e9e82954bc1208010fae9315c18ea1721260b87d048a6e0815334b99cdc3e3e1635041e8206c5e9a09f31bdf87abace6f1e6d299b8348c47821ddb067d82e9c7d195337970085d9c15ce16db041d82cec2d76087b0fc4878246e794537af5a85d0c3e864bd32bba877142c6a2ec4b09bdba5c98ae6c3705208204418220a11066b8275c12620b3b0b9d87cec2db609db0eed82a9c2ff60cfb2e1bc7a94e8416c37b9cb9955c886d743785cc832443cf164378fcc88102886f0801046e87e4c1a460a55063a87f542e424c170ea09175c9eae16430f218550c187a093d2eeb9dcb4192a1d99043c85fec13b608fb0ed38d6a2bbaf080505979eb9c3bb615db2ff39d41a8baf08dd0fc98318c14c616630f3185d4ccdae1e6d0b1f858d4b9ae75f90ba19515cceb966d7b26b858d4b9ae))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21a0e120c28643f118241f420be1059702dc41846e87e4ccf7e16430f218250c2a860bd3061e824f43ea60ad30fc488d056001f841846e87e4c18c61e6351407a10611ba1f9360208318c14c616630f318574c3e5eb70161407010797028041846e87e4ccf7e1e430aa182f4c127a0ad345c082b6c3db615db0b6d8276c3bb616bb05938281c3ace17bb0424b84043e2af800e5c0c2cbccf7d8b81846e87e4ccf7e16430f218250c2a860c3d049e87d4c15a6b000eec0c563c129e08cf0f679717b9b0308dd0fc9aea04124a0d250b9285fbc183e08ef0be796ebc3bb61ffb0b03b5a043f1208496f4082b6c3fb616db041d87dec3c8e1ea7332585af43b066efaef40fda0415de7beb04d18270c573eb680fb40c34256d0330830aa075a062d7615bb0b6d85f6c15b60aa70aa399dbb75039a810b9fae803350308dd0fc9ae80418c60a630b318798c3e5eb7016140a8a07b9021f88e140c2bc5fe02163f4e40b7206bb461ebace40c2124f7d617ad04d191d743b26085b04f987b2c2e5631571d20829bdb102665f0edd7620618921f5d061490af414521e2106648319461a60944c840c2eec118e0c296040c20743e521f0cff80fbc042d7616db0fe3969fbde030849339e82eec13b608272d3f6dc0615b61edb0b6d8276c2d760b27055d8281c190e08270fc4b84043e2a56210537969fc2f26163f3df585eb41826231304d18568c10b60c5b052d9c6a4138609f30ef985fcc573e088b0b958256c2b5616eb0f4587c2469a609a90fd9888a552030c490fae83324eff60911245c856f411a9e10185ae855a45c85c1018fae85e4c2c961e4b04a58552c13e61df30bf98302c3e36099b042d85a6c14360b5b04d18568c85926bbedd00c23743f26346537df8590c3c8609430aa182f4c187a093d0fa982b4c13be0b2f580082b6c3db615db0b6d8276c3bb616bb05038759c2f761f890424be0043e2a1f6517217e0062ff21df915cf879a43bb242bd044985cd42d3a598ad800de7fc2f360c0b04c59f7fc3e2a4dff0b5d87aec2db609db06038231c2ff21df9042887684146215410f0885b542e1963ff8fc4939fc10917dffb2ff8776c13764dff8fc4821249cfe45feb2ffde3bc8bff7beb061f5e7fe2b466cff0b5d87aec137616db04ed8776c3b760c07046387c9cedff4aff0bae82d74103a0c290bb482da42ff14aff8f8a85fe43bf21da10aa085b541722170cb67fc7d742f261f8904249b1fc3e2a6a7f0eed8251c12ce0b67374e8278c9cfe0c3f0f8985eb42cfe475d0ec9825fc10b60c5b0bff827cc3be617cb05358226c3d721f75043f831fc2afe1d7f05bf85dfc3efe08ff067f82bfc2dfe1eff04ff857fc3bfe0bff0f3f826f460b14e7f868499cf42a821dbb0b6a82f04cd0d5a7f8b4e96aaad4ff17bb0b0399cf42ff22b9f0efc879a43bb242bcb63fd61fc3bb617bb0f9385d7416ba081d36dd561fe120e1f0704a38259c8f7609e32b698830c121277deb7dfd9efc15be4446bbdfc206c12b642c8b3dfc7e4ca03e1f6d04769497ad77f65870461820f414660cfd04c950efe2c96094b0aa5827cc2fe60c0b0ae58266c17e60a1b05ad8af34134615a30fae8be7450ba5c3cbf5fc25e4957e1783046b8303c3e9e0bef0acf854fc137e585f0f6f52afea57e0a5f330f54afea83e5c1f1a329fb7cc43e7f3f0520859042f921fc9052b8335c13ae40bf245fc776ce17f1f270473982fe5c027740a05fc7664ed817f3f846e87e4cc3be673f065e8274cf5bd673f846e98cfc2f2a1f950eb78327c3b3e533fa88f82c7ac67f0c49046e87e4cf5be08bd0b218790c1286154305e985f4c187a1f5304ef95f7c1a06723f0eed85eec3ff609c73eef820043c220b41053c95fbc192a1e212b698870ae47f08010aed826ec120e1f0704a38259c3f120849374e8278cffbe0a310f0882d04afde1e210aa085b5410427deebfefc2944afde1d4113e09df7e120a4da2abefd2f7c3bb615db04dd833ecf8921f88a5efc31242f761ffb04e39977cfbbf0a31042887944149a0cc90ece89672cbbf08010f0882d0418f20a792bf782e64192a49eeb0efc2504141e7adebf6fc31242c6236a10528833249dde3aa12e988a7e2f5bf58df0f20856c43b621dc90687876242d761ebb0add85b6c13b617db0f7d82a9c2ff60afb283b5637e11ba1f933d2f82af418c61e630ae98774c2a7a0cd30eef91d7caebf1ddb0f839368a8ebf0d230bdd857ec3ff61d8704e387c9c14ce09b904919157c2eba0b5d040e830a42ed22feaa2afc7c54192a5d1f0624821443ca20cc90514830a4712a156904ae829342c1a0a0d053c5997e2db60b0726d15e97e3f26425f0fb6823b4129e525f84ae9897ef75e1f26a12fd317c2b1e5c5f862795e24a0bd4c5fb22f823bca8bf424723d75917ee53e3d61302f9617efede505f0eed8251c87dd505f84739387ac0bf1f93049282c942e4a08d32dd78776c3ff65d1f04008237414a215810ea09467cb63e15830ec185af4154e1ea70b6d820ec2d760b070b3387f6c3f120849374e9c67e13c64da2a8cfc23743c8e15470ea385b6c2fb6083b056d82a9c2b7616fb0aa087e242f427bd3065c5ca7e10021f930681974c43c360c0b04059347c124a17252dd78776c3ff65d1f0528856043a825b1f0f238551c3a8e16db0bed820ec15b615bb0b7d85504cef61f88ad8fc237416ea1775045a87cd415aa431fa88385502fa3f3ff50fed5747e14621e1111665347e91de7f6f170085d9c11ce16db0eed8791c2d4e7b6eb88fc2864a23f15750f238251c2db61ddb0bb39387e5c02656ebb0fc76ecd88e17bab30fc7cfc3bae170f0ae782efc2c3e1fbf380f82f7ac43f265d04058c9746e215c1f8b458ac2413e6081b2e985507e12964fef19885107e3f26158f04a787b3ceb85481f849185932e03f0a19280fdfdbc848e656f28dd8776c128e676ea7f7c8724ba6177ef853885ca2afdf08010ac08e2743dc17bef94d082d72b7df16c70f6385b6c13b60b270fb39dd0287df16a733b75f7be18f2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eed067185f338623081d0ff6830a410661f651f648de2440b1ad118bb3b34462db623a8c688c292464d9f5118f7982fcc13e617f30bc58252db6c1c511845887cc5f22308d128c86e44712221d4d27739d53c122a1615295d624463dbe0c4f0eefaf845fc220805051782f7cb3f6c610ff08f484417bdbe11840083124122a2bcd04ad8756c16b609f30bf98302c2f160bf30aa58b5a38c23d2110402828bd74231ea50ecc9a0842d224a336508c776c19f6f2118b539273b64230c030ada7484610020c494a0882e4c10b61e5b1c3c827cc18160c71043887bcc2c960a4b0ac0833247a522d2cca08c200418921d630bb19e34469d221991ddc894a44ad22098d408c2535e022b140c408dcb9c3f71f01184a69c6a360230af50ea69709cea9de01185f6926bb4023e1e1046e700462f261d530f3287f0c15460c490fae85ae411865b5133108c51419ba326906349f5434fc308dd051785b4482621f31061982cec2e7616db04ed82b6c3b760b470b6382a9c3dce55d1067a875743b3a0c2905149cf442f4a1ebd315885af43aca76091701855032bc30925069285c94d42dc5e18fc987db411da094f0e9f85cfc3c5e095d13689506b13c30b6d612092bace86e0c95319e787863e322250d0f0c5d34169a165ec0f0c20041892179304298329462820c650664859c43dda17293a088cc1415820b430acc71b86f1226d51305f7eb8610f670c1041d82b9c5c01eae1ae1387ffc14fe8961065f85afc16ae0bf70bfb8753c13de169f049f87f7c2f5a726f58a0b450486de5217042d8316c14b6165b38d48c24c2dbe09f30ef985fcc3fe6092f0f798222c2b5616eb0f45831ac3ffef761045b8d194c9b6a9010aaf826a5ad02541b0eed85eec185217e91fbf7dd862da20c190f989534416761ddb0b6d8576c1376bb618edd9614bb6c33d29265d66d861892179358a0b450486de085b062d8296c2cb671a91849aca8468ca09f30ef985fcc3fe61ef30445856ac2dd60beb0f4587aac3b360c6b0b18878c42b4664db54808292410d23c5d068a824cc5cd98961fb30b51842b621db10ee482f24141e0d0f04fb85eb4e4de52170b7b82864e17e1ddb04dd87623ecc30a410b208204418220a110be487f242c2e0cd704eb8795c2f5a7beb3937ac50413461d43290b8c24c13860a570f8bab184182e16190f98aa6842e760b1512f16b18678e60857050c9c2fd68c31ddb2a0d75187a0c2309358a0935ac2f5a164f0f8f830fc2fbe163f057782864888dc86197008de343f125d710bb37418611baeba10bca87e5410aa0b770eb78327c3b3e085f041787c7c2f5a726f0ea19485c163edba10a9b85864132216d11bac876748d2ddba19e399c47c123deba1e9d08593c2f5a726f290bace861432dd80e9d0c28657b4193a18fc985eec3e4e21a10fb6823b43cb9bda18fc9b26841a4a17250f3b82bbc2f9e17ad3df59c9bc86de09a3290b8270d53421e371e398d1942ede093966c06a6862da22fe2e4d0c23743f2696a106318798c2ba61e0f0f97858fc2f5a726f21b79485c3bbecea12baf953439d431eb71e398d1943ebe0939412065a873242caa10afb87cdc2fbe17ad39378f1cca42e095f59e082b7b9543d52162509111d3941b2a18fae85e4c10b60a5b04f985fcc1036095b0ecd90c9c13459ca1a6b5ac50414b617f30ecd8568ca42e0b37057b8337c41a6165ee250c200418920af5282f9fdbd82021ddb04dd9617c9ad6b141042d8296c2cb609f30bf987fcc3de6081b0ecd831ac134615a304e1b3485ce420ab10b58826c416024efaf390e1c843cbe4db30b9b61c87c6425a6f0f8a8325415e60cf3170087d9c15ce09db041d8281c10f68320f190e39043a6e2c291bd660c8610921f8932a98ae7c857a15410ea08e0cb9a430c2f0fdb830dc78e6162eea90c203c156e0c3f0bd69c9bc78e60b5f290bacf0413bd9921846e87e4d2c42aa210b218790c1286154305979eb9c3bb615db0b6892b04167616db060385b1ced5217f9062682c5410c23de30aa0658863f261f6d0476878bc12ba0b27045385b6c2fb60adb22506a88673821ddb0aed8251d30424d6b58a08216c14b6165b04f985fcc3fe61ef3040d8766c18d615a33c488b804de3a52170b2f82bdc145e0cdf1bd69d4c458522e0134e3660863f261db547e0a7f045c02dbc105179f0c42eba0b5d256082cec2db61d9d0ace876ec47b99fc18bb39d4c42db623a9051763f06c30ec7c10ad185d0c3e864bd30536969bb8f831d9b0bf98296dea825a6eede0c2bd567821f930492834947c625446f9e0ce3343c6db3c1e0e0823743f26aa410f218550c17a61f57040785d3c3bde099f0adfa2b0414320bbf0fe28771410de3e410eed87cec2f76160764e082adcfd7e0b2f0eb29aa03938308b10f9887a4415220c290b0485d4466821f88e0e0c23743f2608050502aa904165e0ab70b218790c2a860bd304c88586411620b3b0b9d85b6c13b60c070bfd829e4192a0b150ed28b4c42ff18ac1846e87e4d548217830b218790c1286154305e987d5c101e174f04cf830f4127a1f53056982865c981b4c19b888ac246622cd40f260f130411e60bbee260fcd04177e9b41055ba9d04165e3093406082b6c2bb616db0eed82cec2d7617bb04589f55ca32180c1cfa098ffc187e17ad58a067d062d7609bb0b6d8776c3b761f3b045887cc43d220a91178069d0612f254d10eed8576c13764dff3cff66d06fd7ec10105978d1950082dc40f9a0c2efdda8215db0eed829b5ea82436f18498f4a4165e89412a6882adbda83b5411849bd5039a8330c93f6f6350617421540faa0c29b56281b541e08082cbc7a528941055b95084f8620b3b0b9d85b6c13b61dbb06038231cedfd89418536b850562830b9368a0c758c2ec64bd2f0a0c216c14b6ba4104f985fcc18e208710f7987a2c78ba30c90b18639068eba1d93042d8796d748209f3060587bcc149652e7345d6e90610b6387904f987bcc6191aa418fc9b89043eda08ed292f82a54c4be1e5cf120d617cec3e) (ReplayFast.packedGroup 6 0x1d9d0504829347992ad911871673c6122ec59106276b3c611ba0af57278bd3c63e321e3d059eb22c329e3b07147d8793c6127284f0d278c2375a5220b0cc278c20043eba08dd0691b25c4197a16d70f07828f42a7a156d0f3687efc2c7e72f562889154597a26b973df582cec3e76085b062d8596c2db61ddb04f9877cc3fe60adb05d39d41c11161ecb0be5820ac1036171b04ad8236c1a36089b063582e0c12b20ab9054ca55c42c6a0bb50f1a820f42b0222390ea082d0c2a82c01105ec87cbb2ae30a7504aab94c34ae31f5d0ea08555417aa0a750446858d43a862239041e725c611bafe710bca87e5410aab43105688d2c41162a59113667f9c611ba1f9362889b544f1220b3b0b9d822ec2db609db0bed82b6c14761dbb0b4385b1c154e09e7061d829ec118e1ee705c3a9e4568e21d5d53e8856743b3a16bd0419830a42f4a1e914438826242ae240510b4a855044a7e0ae4da38c23743f26085d0ff68207410660c290672881647d9230e304c485af4152227e4c438c2075f5221ea8d838c200412aa176305c98216c2cb609f30ff98206c17960c6b5248854e44fda0a74c7d8c200410b6165b55d8827cc3fe61581040d82f2c18d6a490ddd8c7e4c2b3a1d9d4548820cb57631f5d042d8596c13e61ff3040d82f2db522083cd1d8c20041892e5b10464828041a021e6d0aeb8595c11e68fd10b2d87fcc161609390b70796c700a2b9b1047985c3c2c3e4e96dcd8c23743f26eab1725887cf4117a16430f218250c17a617d30507830f4127a156d0f36ac04413be9eb1e28882cec2e761f3b0b6d8276c3bb60adb052385b1c108e750750c88760411a2086105eaad0c3d5630801062487d74156216b104d885524161e1e6d0f7baa0451fa2085b062d827cc3be609eb0bf58206c2dd643bb35dd820f42f6a3a44f258c237511621f190bdb8563c129e1e3d059eac044189ec8b1979c9d41b116308dd0fc98348db2620cbd0ae98774c1a1e0a3d0a9e87efc3cdacbd10b1f89774f7d68fd1042d8316d602209f30ef99dcb48aa21ddf044587b2c2f96082b040d85c6c12b608db068d8226c3f6a0875628882cec3e7616db0eed82b6c174e750705c18256415720a997298888e41686c0115c98794c63eba083d0ff1877f46bc2b931b35887cbbb2631f5d046eac0c42f2a1f95042a87ddc3ade0c9f0b1e874f414be1e6d65e887c7c4bbaa8113df5a3f4410b60c5b052dac04413e61df30bf99dcb4163e088b0f6585f2c105609eb0bf58206c2e36095b046d85b2c1a36089b0f5587ed410eab4310b68820bde862083d1af087f8c3bfa0cd917a687abbe863c43160086d0c63e6246975f4882cec3b3a4358e218c20042f26085305a1888e43e8263750ac0899a418260d212c196c0c7ffa215775808823bd406356e704c3bf744170dffd1f3e8856c43b62b0110b7babf462b126fc304dd63f462f260b930ec99d2ec3ac6435af3e8eaf44ad2da7d18fc9875742b3a1d9d0419830a43d22fa916b486af4767a28bd0e5e8e0b459ba18bd1f0c882b7d6ba1b3d1dae8b4f463f261f6d04768757587a30b270453bf7462db617db056d822eddba31f313560822c39ba31f5d04058866471d9b5d186469b5448aa278910ab6abd443d7a82d112eebab442ec60b93042d827cc11161ecb0be5820ac12b608db40e8b86454fc181d184bc825542ec60b93062d8296c61261df30bf98753411361d9b6008830cc168677b117bc85a44153208b10ed28a5a3d5a308dd628882cec2e7616db04ed876ec154e0a7b0f73a53442d7982d18fae87bcc101609f306058266c10b61e1b0ec982e4ca54209bd14f46534612aa176305c98216c18b609f30ef98256c1a3622890bc987e4c153222390ea182d0c3aa609b3041987fb43aba1d9d061487a4493a20985100a6bd462ada1e6d55a8a214410b6875104f98c24c3a9ad251066f61d4610b609f30f79897754fc21d4d26fb6ad478a220b3b0b9d85b6c13b60adb0edd879ec148e16c704f3829ec118ea7915528a354413e6085b44286354610021f5d0bc987bcc3d9609eb0bf58206c2e36095b12ee820f542a24bd33c688754df4a21fb50ef1829943bfa0b210b6c685462f261f930fff8214c186608330ace87574103a97910614858bc13520ce50fb487f8c2c6a0a9d057885cb3f4a317930fc99e3443aa6f2513ad96a9467bba885110eca4943e4a30d1d04d9939c3a4a349510fae649463eba8851042d8296c612609f30bf987b2c2f96082b040d8256c11b61eab0ecd820f46bc20aa34228821944019845186248df6478f21f7918a2876a419b2f991068a621463eba17930ec982e4c3ac6368d040985f8c704d8051a1fb8287c3cda09f30479833bc103664513a5d63e463eba0cdd11dc8a523af2334950b5e65e463f26085d618869e4615a208d17c88830a42a82081d7d4887aa4184233a90eae62e461002f5117ec8856043be21e350596827adcd2215eafec8c31c42aaa0bcd33838dee415d5ad918fb28248b9b2308dd2f43ac8441099b5918f98822c415221e9136d86964644ba0b3ae2c8c2bd5912185918f2d8c923f3230c490fae85e4c3e4609330b5c833e43aa63eaf0634831cc13fa09d8f0c8c7534ea9da1918aa0856d477c6085d0fc66fa462e620b3b0b9d85b6c13b616c704638213410ba0b0ceb48ce3241986088cf348c27cc3be6178b0f25b6d83f523081d045488053b5231f590a9c66a4665b20b46f548cb804f3ce1730e548c7934b90d8a918619830a4145273d0e948c2f5412fa1f0cf148c7a445fa1a29186388e1e599221f5d05c985d8c3ac6083d3c688eee39923081b050d827cc2fe6178b04a58cee3c92308d105266924610021f5d1522874e42a72083d0ae0857f414e9a8918477b22463a9a62aec448c20bc2da234b10b9882cec2e7616db04ed876ec2d8e1767046382134c0f60b0cd788c5d74e1827beec788c5d746d720b27045385b6c2fb61dbb045da1c463e6208b10ba88b6a3b6231f93067982bcc2b9e1fbf3c48820cbe6230c49052487544b6a2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9430aa182f4c19ae0c3d049e82efc3b8aeda90f8aa8623e75308dd0fc9b36a4197a0abd0ae98275c19a61fbf0ee2b1b255b52eda9a788b98235b531f157964736a7e35295a90bcb8327cbdaa0a5ecad4e16a5115208110608baa430b531f930fb6823b42aae094f0f9f87714ab6e780f17327c6a74352155704a78327da7a1e1a9bf9d82ae3435392a90b20820441822161105c0831042e620b3b0b9d822ec2db609db0bed8291c2d8e176704238231c114e77410fc9879b42adaa4f10ff6821741066fd290ada91a5b255308dd5e5487714ddaaf4f1278893eeb795315cf052fa92a3395315a10f987b2a62bc20a17048b85a5c3b2e09570fab85b5dc95388a95254ff9c5cc11c4a9f85485784142e09170b4b8765c12ae1f570b6bae8a31153e58917007c2a7fe52f5290ad8876c55fa1e0a98b68b5ca42e61c0a985c4922fc1375ff2985208590410220c110508858442f921fc9066b8275df651d729859d822ec2db617db0bb38229cee81fb298b9882cec2e7616db04ed85b1c154e17670bfd8231c11ba1f936e94820cd9a5216bd7e94c567414460a4cee94c7fb42d861f0cf694c2374876ecd29856185e6418f1f529846ea80a4100a99290bca87e5410aa1d6f064f8767c10be8890cc94fc4a42b1e094f044795e24a9a1f129846e87e4de852da290b218790c128615430be9830f4165e3d313d738776c188e08b10b9d8276c2ff608c7063c87c342e1a0b990ef682f537453a5096514768a63f26c3d15914a57859453ad111700bf9c55e21b229846e87e4c1a461dd3051e854f43e5e45512a688776c2bb60ba705c195ac43b321f38fa14c7e4c3eda08ed0676874fc2e7e1e2f04c8823742da21731059d85cec2db609db0b6382a9c118e0a4d0f868588c9f61a0298fc9ae7243eda08ed067687f4c129e16ef064f874fc2e7ed3d105b987c54192a1f3f61e8825742ada1e6d0bef9efad1fa2085b04f98d03c1676173b0f9d85b6c13b61ddb056d87bec180e16c70bfd8211c118e0cfb4ae485b44149a09c305518750c959d95c98f17826e5a4a21ebd49a49779c17a9b9c9f0e482094131e096f0ef787fbd4a12e58917009dd0411128050f0e4c7e4dae120b730f8a833cc15e6f0c9556485c943cee158f0eb785fbc183e09c90b0fb2f444bbacd48e364c5d9c15ce36850b6d820ec1676087b43886ab27cb12ef494cc4bcb2611ba1f9322a8b144416761f3b0b6d8776c15b616c70633826ec174e8989046e8348c5c020a3d0a9e82e0cea0e0ab95c648212538121f88dc64c348c14ba0b990aa08234417b20861240f7c3263f269f490edb879dc16ee080f0f07820cc2ece16db059db14433e93093971a47bd2611ba1f930bca87e5410aa1d6f0ecf8217c106617670fb382b9c2db609db041d87d1c3d8e087b49a48207418ba0c2905688213326930991058678d263f268d890b928563c3ade17ef060f827242c3ecbd166a4f81242f9ee549668882b6baa930859276082ae3ca9308dd76e882cec3e76a6490b6d8776c3cda0aa7067d82bbd1fa27beb042d8316c13e61df3044587b2c2f96082b04ad8236da4a2089b0f5eb004449f209550b5e82d0c45120a9917bc6992610021f3b0eed826ec19f61f89042482bc42f6217710aa089f043c4217a1068482abc2b02173905778219418260a9911898216c18b60a5b04f9877cc2fe6088b0f6585f2c1056162b0b958256c11b6d251044d8766c2c8ac011127c875542c0a0ca505a1970cbc09308dd0b68aa6843e621623059d85cec3e7616db04ed8776c15b60cbb06038571c3f8e0aa70ab3830ec118e09bb067d857e42d7a7a9705ec8776489d60ab90aa08224c14fa0a910b1085c34111a1f710ec6856342cba0ccd0fc482ab43e118d898fc9b66243b3e085f0419b96262ece0ae70b6d820ec1676087b1b9c76627d312998984679107bd31308dd0fc9b1a25131316430f218250c2a860c3d049ea86278a22a9a1059d87cec2db61ddb056d876ec3af60a470b63826ecea0e8f09052e879b5c922a190e344c23741a46db1165e89e2445c020a3d0a9e915458a220b3b0b9d87cec2db609db0eed82b6c3b761d7b0b638319c108e08c704dd82e9cea0e0b8304ac82ae4153245e73358820041a46092347848597414ba1e6d0b1fa3f4410b60c5b0b2d827cc3be61ff3040d85c6c1a360c6b4ab887f543c6a164d0ac0be4454ae18f098fc49954d6e1317a10f1c75c27b612bb0959848563c3adea908c384c302c3b8628ecdd84c22254761db09f2848587d66120a5f0fdf8573c177efe70d984c237506121f95042a8767c10becd08c184f9824119eec08de84c59d4b14e7c26ce84c76943f71ed0984588a6151e21cd09f148beb84b7de0c290568876741099e5098479b64234a130b27045385b6c2fb608bb5ac8764276212158f0eb7a80c3521356e704c38761cd36e0b86d884c23743f26ce090f9e822f42c861e4304a1830f4127ae6090ab6879b53d61ce09fcf8b682410bee29110049c3045d01e609af62b1444f872081d059d876747961da09f604823741a4623c10eed8576c13760cfb05d39bc74147a153d05c1b090419720ab90424a70262f425086f604c7b3d4021ac09841e8d7843fc616350efe829d415b23238f204ee0242ede0b5f0ab6879b59011b809d1d8a5bc55122c89104efad7c39013b5f10fcb823dc3ebe1f8f048f8237c3cbe165f04799efad1fa2085b062d827cc3be60d1b36a891544f122dbf10f5e85d0c16aa2239054c88a24b7220ab8edf8f2fc42da20ad104688ae0b97e31f314d4882cec2e760cf50b6d8276c3b760a470b6387b9d77620a4d66c88270c3b020aa3537887d0c8461b5f1d1d8b97c3abe3cbd14a78a3f43cbe396f17cf8b164411e60bdefcf8eb3c539e296f162c882c7c3bbe0af70ab6879b417be0cdf65e8a3f4410b694f104f98222c3d9617cb04158256c11b66d5122a89e2454fc281d1692865bc6b84e1d4d062b69bc63f260d233bd88989416a61541046887cc4167616db051d876ec168e16c70633830a419ea) (ReplayFast.packedGroup 6 0x4eaef91cc2d358471b239b9578251ba47308df2c2f82f7ccfd650a6e11cc23cde8b1823986248332412223aa104188553416a1ac3984008206c14361e1b6648827cc2fe60c0b0b4585e2c1296080b0b4485604189216f145ec833239073178b05259ae8413e60c0b0f2d82e4cdb425ea0e01cc7d753fb20a4b35d08302d0b219fd9862487d743d121689043885bc41992164b04f98216c7fb21d93041e833f44a51bbd98400831241542158105609973c10618bd98400831243c521fb11582820c3c7b31793275793e1c4b5983d98aa68554456121630eeecc23742f2a1f950aba8247b9bb30bd1456cb5764af1239c0eaecc237506d217950fcab1766799a091ec2ecce704b1621ddb0aedba76333b346070fae7a7663f265ec53e1c876742b3a0833060e830a43b7616db059d91dc303b3177505babbb641442177d29b77bb676db21f390430855031db3231306099e2eb6db308dd7d6c85dd416ea1f390aeaa1b66120616bcfd6cdef4c11b9bad984bc85b4482625ec5225887cc395b37baf1ce062b663eba17930fff876d5aab21da305d185e8c3f460953056b87b5c2c1e090f0b678207c3f3e0b3f0adf82afc2c32e8d95c6c879b42ada54570bdf6e36684a679fb0fe285efbd1b361870bdf823cc1726085b062d8596c13e61df30ff987bcc2dd60c6b7dac879b4147ef75947aca92a42bbd8f598ea690e9beeb308017f388577c3a9a0a5505e6831d42e823e6cfdacf6d64453279faedacfad64f3f59b5984c8bb423d6b37f1d45c8828fb96b30801042d827cc3d96172b0ecc87a955ab22e0126e08759418de309d0b2282a843db1ad598bb38239c2db61ddb0fbdbc843aab317930fffaa9642f0615530bab8235c3fee0c0f0fa782fbc2b3e153f04df822fc2c32a15904029cd041a5da159ff2c834bcb3f6da58ff2cc25e5b4b2f6591700679663dca1dc50be287de4628a09d8fb2cc5d9c11ce0ce70b6d8776c2fb61f7b05fd85a9c3bf65076ed2cdcd543a9aa4a90f6f6a9663ffebb69065f85afc3aae0b5705fb85fdc3a9e1eef04f785a7c127e94190fff87afc11e60c190f52ad163e8b3b2a158a06d167d6321f15044487ffc1272fc996dcc85b7d8a220b3b0b9d87cec2db609db0eed82b6c14761e070b638349c154e1707067db3464120a08dd0fc9990dd9f5215410b5e830e411a209b5065c8318417fa0d090504859342ce61f9cedccc7ffc3a9a57275950ac5043b8a17af668c8776c3e7615fb0ffd8581d9b32ca9904dc877642da21d99497496d6b9b3308dd0fbd823ec15f616db04ed85f6c15b60a3b0553830ec2e0e15bb70cc821643f3270bb0b5e85504136a0909046883183c33308015d4cb3a643c42090904689305c18c208c10fea831d39d3308010aa0875042ee24c170ac485c842c120c75111a831542c41ba998fec855042ee215850ea285623953325030fec820e545320ab92dc8b8a6689d60878d14cc237410b21f99218f7f2663ffec5910b6fb14441676173b0f9d822ec2db609db0eed85f6c15b61efb06038781c2d8e0aa70bfd85c1c19f61fe74b8c826e59a32090567d4823742d7a08dd0fc98348cbbce09913ad88550414f20bfd0ffe823442d86164d0b3985bcb2e3308dd0b68bd065b63216bd0b118200c3ff1db19846e821f4959deb198fffb78642dbe1d4d5950ac5043b8a17af628c8759416cacd190eed85eec2bf61ffb0614826e46599cd198f1d85a9c11ba20411fb282164121208d16bc87146611ba0d230b4a8261c3b0e0b870b6d8776c2fb60adb044382a9c174e20411fb29fcec10b270bb04848e0241705de19e364b14441676173b045d85b6c13b617db056d876ec3df616c7053d85fec170e1695450c98b048de20c290f48bc863143309b9590c7c8663c3a5bf0d90cc23743f2609913ad89779d9a520a792dc8855042d861ffd04689b42c1065cc198eeda30662bb6f419867d85a9d41d1d4198bed8339b28331fff0402be064125dc4198ff4877a41851f819846eb5fa42e2a08950ff4877a418521dbb05dd85eec2db609db0eed87dec17f60a070aed85a9c959ea0e9043e96e4410060bfd114482ee43bf1d7e9df7482645dbd21f15064aa03a41a4616d1049882cec2e761f3b3ad885b6c13b61ddb060382a9c2ff60cfb05d3bb4a4959e44eb05c182ee44511ede9e2f4a57a42da20931045d85f6c170e2feacaf4c2c5411caca117c74717a63f260adb0aed85b6c3bb60b3b05fd8261c2f7608e704988334418521da50b4a823943df208330b61829e37dd316d1046ea8ba43e2a0c954fb482b6c3db60bdb0fed85b6c13b617db041d82cec3ef60b0705038341c3d4e09314974877642fb2090567d485af325d315f90edc85ce345d3a4e9056d87b6c2bb616db04ed8776c16760987050385eec12621691061487d95a1d24720d274e63a411ca20af7c74c7cec2f7608e73463663a67e5e1ddb0f9d8581c3b0e47210498b43a62d2a1e230bdc85fe341d30cb93d4b82ae301d315db1c5e8776c15923c3ecfb4c7e4c95820b3b0b9d87cec2db609db0eed8301c2ff61fa7067d92b3c2e6643e6ddb4c5865b6d38e695734a5bc5c3220b1f0eef82bdc189e08ef04ef82b7c3ede0a574ab460da6e9d679e91bc68e704ee761ddb04b48576cd5760c28fab4c7cec2f765f10eab4c75947b99956985ef823cdb2d26187235893c457cd2378cecb4c7714f1222e0168b4b2f4562d2e4093cfd6c5a65852b910e8b4c2014145ec1690f52b284382d31f3b1e1f85a441161be698bb8875c560220a5753786b9a6142ee1910b7b639a611ba0af56254ab1a43c8209410ad8876c417620a0f068785c3c3b8a0a770ac485aec3d7615bb0b6d8276c2fb60887055385c1c15f6dc691c8185af3b8d308dd042c8f9941571ac698fc9a3ea410520925069282c94132e158f0eb785fbc183e161f0ee282abd10d24f1176e8880c47c818869846e82b6c3db61fdb0b6d8276c10761f7b05838321c3d4ecfa90b5e820e4ba2e0cb8e7d4f552411b98fa9846e87e4de7521f3d045e8590c3c86)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16db0bed856ecd9a5cf85bf98953bb1f0b9b85046e7de1611ba1fff6f0299a2db70a155f7d6ca64142db61f7b4dc276e1610dae4b8cdc2d992c86a20ab8d5c2c751ca33e083b041085bec1571d3859ed0a4e16162277faf1c2cf8856e11a385866e8308b870b1dbf2525823cc2d06630aeec2fca15db099d858eedb58e3db0b1f937a42a86143eda08ed067682b7c12ba0b270b9387c9c2db609db0eed82b6c2d8e08c704dd87e24109291850aa082f04e21191858ad087e841099a185f7428340c2d060bdf4e029c2fc3bb6f418f742eb0155d0bd6053cfd73a163f261fff0ed18574c137e16bf0fdf823cc2d06cf0504369d7e43a865c856adc8d843550b1683062f72a162d068a858436ab013e50b0b3f0bdf9192d190992858fff822fc157e0bf71fd6824bbf90b081b050d827cc2fe6168b04a588383990b1ef37b02632162d06ac04fa42e7814475a081b050d8786c13e617f3060585a2c1296080b1b08a28e3d10bbb69055b6a21776d21e36e442c23743f26164304a185f4cc8621f4720d78331b810bd6816120821243ee2519f0bba9ba74fa3efad8e782eb1e46c22cc78fb82eeda43d6db7058bab82b5cb84d97058436a2b63ce0b7fdd179069c1614dac238e382c5dd414420ab8fd82fd415060a08497182bac1615b615db0b6d8776c167617bb0f98b3fe41161e3059df782cec2db6bb60c182c5aec137616db0eed87cec3e6208b14e54879a44469f5058fc485aec137616db0eed82b6dead1c5058bba82dd43f828d40dc82c2b6c3b7677bacc82c2b6c3b760aa77d6ca83a415f617db0add87e241092673d6f027041617c67c06c082c7d0db809fe05857d85f6c2b75de058566bab833c0babb928538d8435c0b8e0553028237b1c0b0c6d3cfd7d816129634656d9c75816e20e4d6acb02dfc749ad5e605f30482f7b4c0b4c9d17e1718162a9a99b9563c899753572b478cd02d429c4cbaabb8d502cb804425a541ac502f76e42f25f205b04382ae3640b0cfb0b539db05f5b26086d102c99751471c2058ad1882842e861f433955770162dda3a88ce02c576c901eeab8d602e15e416e60c951700833cc15e617670fb38239c15ce16db04ed8776c107616bb0fbd8791c16f61ec70aed85a9c10f68ff977fc85d35bbb22ead2c297ffe61002a2910ac0ab0e58071eff9f57cb8be35ff386f9046e73fe63e527e08c7fcc7d742f26e5f905d185e8c3ca609530b0785b3c3f3e15dd052985efc3d26085b052d8596c13e617f30ff987bcc2c960a9b0f458766c18d6adf90b5ba2b6595b2175ed6fcd0f6c2ebefad90424a83a419723e214784797e610020c4978fc82ac42d6209b10fa4876dc16ee1ff76e9c727e617321799279d7c7e63eba1793677c87e0c10861f4f0acf876fc19461d9b0bf98296c8f96655329ed73be755f208050502babe535f2faf96aac820dc939e0c36c37cc31f413c5faf9861787e3cea621d36cd7ccbab4848deaf9f97c8237355f308dd517cb8be5e5f317950fca854dd15b2c5d8f17cd107cb0a5a2f985e8af3e4131e096f2c296f3e741f2abb9046ebd3e42f2a1f95042ab19e3e9f3088917569111d16f238892bc39419d5a72e1b91a32b46e5757209f30435944641036095b0bf98766c2b4695b941bc683e7caf2dd7975bc8c32419c21ef30af982fcc10165c391b889a1e558f2441f04f9877cc2fe60c0b042d85a6c3ab61e1b21c3b48e3d6f3f37945bc8bab4888d8b798fc79614be6f31db51c448d84480f2ac796adc9107d06f308af7ebcda4a4159242a8eebcc23742f2a1f95058f8297ca23e091f1b08901e4b16ad5b8f2bcd3d9c883eddd92c29615e79bb20889779ca92e592f279fb54bcd5e25ac71c979846e85e543f2a085505bb825bc2b3e15370502b71e4163e5bef38609417d5e221ddb059385c9c128e16db04ed85d9c118ed279633cfe9e50cf3533f048f7e9e7cb7257872833ab4e410a2e1b906268d194138651195d5c749e7bbb23611203c970e43a8609c30686981ec3f19dc79a7b38247d64721574d63cec4e43eb9cc79efdca66e5c272b479840087d7507b216310b28825449ddec07904f98266c134642c90ee18556c16b6083d0ef98302cc34e0c8b0aa5baee380f308010f798222c2c96ebb8efdcc20043ee6091515e69542d07b2095b0aad82d6c13e61df3060585a2c1916154b0b188594412a2ebb9c11c85603577350a741dc82454579a095b05ad827cc1816168b0aa593abb07731793729c8d195bb73164b0aa59c81c13e60c0b04cd82d6cc611b5b9859095fbbab737bb521ba656e7e3721f5cf2dcc2454579a095b0ead827cc2fe60bf368dc666e62d16098b04f98302c2f36ce38f8dcd32149a32083ce8dcc5a2c2f56bab8f0dcc20043eba164b0f258252c2a9609f30ef985fcc181617ab04cd82eac14360b5b0b3abb4e46eda09a3057e832841669bab98f3aa1ce42ce99ab9a1df8d193d5730adb1721887e42db6156925e56cae63eba17930fc18210c3fee0cb70b518266c3b36179b1a33827cc2fe60c0b0bb08592c10d6098b3e2a879d3c97308f32534692e6a55e1ddb0aed826ec19f60947785c854dc106e44477f9c938ebe173174d485c6c2e612ca1f1d0b34642e7bbb22ead3cfd682e62c120b650462602e62f22df38ff9cfeb84b0a5bf398eb88ad03be73081d0ed287aa3de7316cf0fcf85addce720b4d0ba68577ca03e175ef39cd69bc2f7da73984118599419f187398400878c5b4721630ed9cc200415161e8b04a58326c3d361d9b0b18883849d5e08c30b51980f4184615813475a08e3ba730b012efd674e6c4b60800f69cef4243eb9ad398f798202c13e60c0b0bd58266c3c3667b2f29cc5e4ca14e893904f985a2c13364eaf0ad18552ce40e1f431e74624e62c96095b71ec6c4e610165c3930d3a1c23c27334650b258252c2a9609f30bf98302c13360a1b05ad93aa39c7377bf04d1638e6154e0afb50746d8e6f75ed6398ec387c9c56a20b5d0fc9986bc716215733cc0768e62d825366cd1cc2d34a42e436f12d6a28e668ca) (ReplayFast.packedGroup 6 0x17410be69f6847e5e61690524828a43bb617bb35a37705610021f5d0bc98268c2b46ce394db09c4842f661dbd0e9a85d041a2a7fe90b967e0562e9ae4b8dc0ac2994aa02094514ee834542e0a0b05380c7c0563eba20a10fe196d44154617d10f2887f443b7a15bd73f277f9610021f5d048c8346416321d8f0f0085c043dba5740cbf2c2db55809e7e596bc829c43b81c7e58fae833744432781905a68230b37cb08e357327af9610021f5d132e92ef58c0a99d91df6874e53472bbd966f283005576208a172b285d8c2f7a48b90418737961002158111f6b01e36bcb0c49068a85914154a371cd2f2c20043fe28ed90b2287a842dca5832ccf2dc0442e59e9e59864bffe353cb76c17d6c9fceb13cb1f93056d8576c2db61ddb04c38239c5c0226dec0f2e2b642a6dfee5db82a5bc42e9a8e69040b7bb963a9ae4a9068f73b9715b20bd6c772c5f15abe1f6e5840096ac43eb9d6e5846e8576c13760cfb054385a9c7ecaf2e57902824243fb217fd11448cce42b11f2e5846e8576c19f616a71fb2bc8142d7a1fd912a07f396572a1d36de72c7c7418e5dce5c60ca73963bb61f3b1c666b397ac729c050eed826ec2ef60cfb0b53a306584820849065cbc815c709b8e5db8285a0c2bad98e58bb8875c458b1a8e59c8485a2b91cb1e1b06059021d9921b0e58436823dba1cb0c11050887a5c11ae0857064b8305c2e9a2d5d7a4287c5c14aed56906038281c2db609db059387d9cc17da765c9b2bba1410220c11042b8325c1a62db690f9d87eb43bb61e5704dd82c2584819365867b821b5b6d1a365850cbb59410220a115eb2c76643d4a88113b607b5972aca15b105d8821243d7609db0b839680b2acb42473cfd79596100215810f88822841061f9658b0cb2b6372cb16c30686765962bb6b204ccb2c5eed12c9e965e4fc8237352cb91652e98ac59312cb1f2749d08968362cb50a71864b94e322cb081b050d8786c13e617f3060585a2c1296080b186493abb5ccb0c490bc98304d03c21d53053292ccc114a0cc90bf8ac2e43e3a428b06289c22b34cb50a74532b081354cbc2052e0fa29961336159b05cd827cc3be61ff30be5820ac14d6095b04b5826ac2d72d324f632d368c160e61ef0b83631962d7615bb0b6d85f6c15b60afb0aa3832e58e0a5fe6fc32f3a143ebdb865846e85e543f2a0c9f0ecfa19e390cb08dd057abe2959f4a17950fca85e5c193e1d9f042f875d57f4b1e4704a385b6c3bb61767585273e97374a0811050887f2419ae09d70f8b9506c3bb61ffb04338239c5c02a424cdd2f1785174a0b2f0f97b9893174bdca5046e8348cdd621ddb0bdd87fec2c0e1f2704338239d554afaa577528325415e62e01051e87efc3d865d31060d877cc19160c8d70d2826a41852c1a5053cb8a943e520aa90424825742b76178d34857869618929385066470696d35e1db90f9482ae5fc0a0848cf52c5eb59989eea5846e87e4c1a46d63905ae828f42ea61d9d0f61830a43b4a450934d77ea96129617f3050d974c43f7ee624d552c23743f2616430f218250c2a86f4a57152c7c54192a17f9053c821443c220a30ee52c5a2c13e6081b2e9887efc177ee624fa52d5b4c86120c28ea52c2b6c3fb616db041d87dec3d4e8f84fc52c30bc16be095f048f8215c3ebe8c190eed8239d614b2e016b1c74296cc965efac852c297dcc49e0a5d712974c4a83e7edf040d8306c14361e1b04f9877cc2fe60c0b0b55879ac13360c8b061587f2c2cd61d5b040585ae54a4ad325295f82d7c12be091f042b87d7d9a49d325862485e4d4c4af825047a859943cca0cc90ea982c443e8609ed0ffa7349650ca9c05282f8776c13760cfb2124b09034a4b0801062482db416be091f042b87d7c7e5e1ea50ecc8776c2bf61ffb04dc87ee410f21e110ea1828c43d4609210f2885544dade0cc8d712dd3bc11be0bbf0fdf8775c14be1f3f7312d091d6c71a62584008554410460a310b1882c441a2257ef059085c85d84a09f30b558266c3d461ef50fa19e0f49f5e176b0b728302c1456477af612fd0941891ac258eed87fec10cea424fa12c592c2f96082b066485ae54e71a425a4d78ad44174a7872fc12c200418920d157012879442aa20a510664823d42b020b2904609af73c04b080105188c1041a22b5b8ffe2c7ffd018a092f460c8776c3a7617bb0ffd8761c11cec9450f5f87ffc2d065d3104418557c10360c1b050d875b412da09f30ef985fcc3fbe170b0b45822ac2d561f1b04cd8216c2eb60c8b05558336c12961d5b72e2832e41572664b05eca8a63cb8b1f7b047d82bec2db609db0bed82b6c3c0e17070f33856ec189217930fc9876643d4ac2c50fd285b942d2a9ac50524828a50d8a1d5304d987ecc10661ea30b9982ccc11861e790fc282bd4c51186c58bc98214c3ac658bb0ab266b1610020c490bc98f684b7f608690ea9828c42c62810505a087c43858b0c49068aaa31413520a490614875c5e98a1588e662c5e4c11c6cf84fa62c23741a0a1d992d0185a943f0a090506198278c3cfa09090f3c856442a81a8c5862485e4c7b420aa504948754ceff60be30be182c7418e580c5840087ffc12f292850aaf825b43d7e52ef0fef82c0ca83e5c1f040d8306c14367edf04f9877cc2fe616ab042d85d6c13960c2b0fe58756c2d722e8d0fbd823ec2db609db0f7d8781c2ff6170704dca9515488a0b2104ec821156a8b0c1304828564c12c64da2d2a2c5e4c2dca16650f328f6843aa61eed0eb190d3c3a65c9458af485fa41851f1458fff87afc11e616832e988557c10360c1b050d8786c13e61df30bf98302c2d1616ab06158252c3f961d5b04058d195108a092f3f6f85ae5f08a1f890424bf115488a166504328f6842f5e0a290b04830a4ccfa588b0bdd7f116100209590590832e42b021f7b0ea082d042db60a315c828794414523da0d222cc10451ae1e511ed07e1162d7615bb0b6d85f6c154e0afb70d47211674f21ea2c422f0114109216bb0add85b6c2fb60adb471c701163ae21d99055c87dec15f6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8575a32587a4c10b60a5b1333827cc2fe617616642625d610021f5d433a826542b2a1d9505ca85b7558ea636f057abb9d53ceb1dad3cfd7b9d62f26f6e50fd5821ac3be617f30b758226c3b3615a312ac8230b0ceba2755872ac04415ee9a75eb728776c2f76167b0ec387a9524eabf390b4a649d63d4a80b93dfd689d718ea7354e13aebc44194e083b0bc38bfabb8eb1f5d05eeb0e143abdac758b369a9bb98ebb8e50fcb631d63b5aca84fa3ac2c3c18be15d70bdf876fc11be0a1963daa5ed4136db8758681a7ed43d4a1d996bda85a5416caf075855c918843ef608fb061485b6c13b616910f7d85fec13729d08cfdac261c3b0e16db0eed82b6c154e0cfb790275ed63aca4dc0cbdadcd044581e7b5bcfd876b576d1c7b59fd6935a4115dfbb5847982c3c18be15d70bdf876fc139e08df15e68756c2fe60bf3050d88eb414329db504dbaeda43b5a8e04cedad9e9c6c22f48572dc8d62410a20bdf0ed6877643aca75ef0ffc87a943c4616953a4397883336bd9650eed85eec4342f6b4c4dac7e4c3d4a1d990b4aad9543aca0b6504dc830a410f21fb90f94adad43e661f857d6c97174160df6b585b6b98936d6b1f930ecc87ee410f21f290f9987e14160e17070b6d8276c15b608fb342872ad63b3217910fdc7cad615aa1f7cd95af9cd413bdd2b585a6a6813256b083b0f53beb63456bbcb52dd7a0ad63bb617bb64a26f2d7ad0208492dd78776c2f76e8b50b6d87dec3c8ec4b50f53820ec3fb65852e25ac2375f5b2177505ba832e415aa86d8f45ac2a9db3aa99d4e45aea905116b156f785aea90410520a190b0f823cde86a0d036b40821243f1208dd55c2a675416ea16db0fd087dec19720ab90481a8a63ce6b08dd0fc987ffc2c861e4304a182f4c2fa60c3d049e87d4c15a60cbf050cb2215b46ad6350b5d87aec137616db04ed8776c3b761e07044385b1c2b8e1fc70ab385c1c118e1e6706668278d5c6a81350aa0a6594116a1f15064a87e34189a6ee70ece876843e2690810f6282414170981358b6a85c34178217c14cb2832543f09ae35ae03855042daa170d0ec8a08d3ac6b1f89042485dc42a825c07050487b1c13b69080ed1ac2b6c3db615db0b6d8276c3bb616bb0fa387b1c2f761f890424b0205046b0c290ab4879a41499dc35856d992743f12eb050424730d612ba0a950f2e7d0d7486a082504bb8263c12de701ed21ac2375d06a17950fca87ddc3ade0a19299f7a0d717aa1fc50ee2b40d43c821dc951b2740d611ba8fd50f8c832642b1e0a8f050c9417cf3861ddb0543a82e5f5c20c28c7eae8d94155ed681050cb0904109209090bb88550415b61fdb0b6d820ec3c8e1ea77d6c96c7b17ab93d5048785b3c103ee240c9eac7e4d53aa0b250abb8563c11a60a196b40821250baa99d50b6d82c1c2cce95d5066ab02132baba5d5056a9c67b4bab177557fc9368b0bab1e470b6d82a9db3abfad955c26675615b60aa733b76a757adaa08050502a07543c8217d7043b858641322aa0570546075611baf6d53fb79417c3bb60cfb04a385a9c6d5a676efb6ac5864106ec1c0eb6af9b542f6eb3a0f36af890419620c0f6e6a85864e17e1ddb04a385a9df5b208dd0bba82dd415aa16bd0481832e419f61ddb0f9d8ad44121a08b0ee6affd542fad9cd5d612bb35611ba09470b539db05f5b2179911c282dd329ab0c9505798b8042ece16db0fbd82fec2f4e43e7053c7a35611ba90d50bca87e541432bfa50aba7435768c217bac86ac2864888ea979606ac33cc15e6441effaac7904128215b10ed8857243b920a1705db8343c2f0216c942aa876b414da0a1905c485aec3d7609bb0add85b6c13b61ddb0bed87bec154e17670a9d85fec3f4e1f27057d8551c5c02fad966aa82d34ee8216f6e6aac23752aaa16f73f5fb429410ed9555857a87e451f0a09b952126155797a29e55050cbe953b2ab1fff0f4a82e5c3aee177705c7855bc113e0a9f04cf85e7c1432be550f0f821b5d8a9be55f72a876b4888d9e558f74ba793dcab08897d2a6b9562f2608532c5063957f5b2e9653b606d9563f266d836cb26595611ce0ce7532ac776c2fb616a754f27e957e4aa1e19048b85edc171ef815560282db43f1df255c12a8285c3b2eb7050ba687e5c16da4446c12ae31543d2a1777762a82db52ac9ec55ad839e0eb58ab0b6d0f368797b18abf0550ad8876c4176ef815067b82db4171216bb04dd85b6c3bb617670f938b804ee82f2390b7b7c15610021f5d0bc9b7f95580ac83965e8a5f95f02a091f0ab6879b43cbe7beb3660a3f4468ca085b062d8296c2cb609f30ef985fcc3fe6160b044582e2c16961ecb0be5820ac2c56172b0ed5829ac11d609eb0bf58206c2e360a9b04ad8236c14161f0b0ec58752c2d960d2b0655856ac12d616eb05f58346c11361f5b0f4587aac3ed60b0b05e5831ac2d72ebe54c4a856058d2a9e95042982f8d8fca083d0bb1af8533d2b0c490bc98754d2d2a0cc9055287bb4122277eecb4ac31241492f495434a71a562a9a71a8c34ac7d742f26cc95041e87f8df92a0aa30499834543f4a0c6504d787a95adca1ddb0ec38239c50b1fc958fae8270c2dfa0afd30089884533c9cc958fae833745b39f4958fae859943ca20d151e3c8a08c194a0cdd0b02827641826b5e4cc4ac2004189217930f10830056a2a1d530eb1bac5414920c5105f88cb7c169a154d408a82c842e428f150b328c1031e2b1f5d4b8a87f8c5b3a083ccb8ac7d742f26172d3108832942a66093329b0a8e141545eb15862487d7419920aa50f76a04143a660b43041e823543fc6153504e6bb4546022ce3954807b4561002154d0f918c11415421dfcda8ac5e4c1366085305f1ba455322a0c2f648a8314417e2b0b8cc8ac2944b6a1e915cdf287fc4d80dc91584d7875943d4ad6e544f28776c2a82472110f58df0b022b0c4905248afb37c2b0801062487ffc2b02f0150faa87b64185eb81504d787595b82a0b4d6d0a87d043d828d11603c768563f7a1f23450ab01e412cabce4c50ac20041892) (ReplayFast.packedGroup 6 0x17010f6e828641112d72d0feb82815b9e9d72df396876b4cd9de72dc396875358dc2084ec396cbd5cae821dc52c078323b365b1f5d0bc9ab4b4174617a30f298254c15ae160f056e8577418a60a534e9685adc8c968ad8ce96c28142e9a8574d696f94b56a5a0bd12525a2b636a5b0cb7050285d35b8e9e52d8444a3f35df9ae92d04aba64b5625a1f36cc96c2f452e09e92d8fffb1f343aaeb12d4b82822db625b0a050ba68b575e90a086d0fffb9f343b8ae82d065f85afc16ae17f70ea7827bc2d3e093f0bd7824bc2dbe1dd90eb287a943b32c22d047888105056a1739102082bec3bb617db0bdd859ec2b7651331af2708b6fda609c30b9c881043ef60afb0eed85b6c2fb617bb0b0382b6c2b760a2764a287fe4b0a6176d0ee885744161298e50ac47a0b63f26c7cd0fb6823b42aae1df704a78327c175e1e2f0eec828653f9a1e6d600685f7b3f9b2211661a7bf363ffe16ef63e687bbb1f9b1fff0afbb1f3417edd7cd8b44831c45239e7cd8ba6b31d5c971c7cdd3fa828643f26b9cd0412834942e4a169704cb879dc2aee158f0eb7b77343b5a1e6d544282bbc140a174d60067773610daa885050285d347112db853f6985f3c3b8a09c30557877643bf220a50b037e7362f32e298dce6c23743f2684cd0402828151feafecd065e82af418c61e6304eb8343dee0a1dad76327fb37d89ac2cd4066adb35ed9a8ecd5742aeda31d9b08176b667db362bc2d6ccdb66c245dad9be6cd058ba2a13cd9b08dd45428204418220a11060b87c5c12620b3b0b9d87cec2db609db0eed8301c154e17fb067d98edb859b1dad73fa85f5c69120c17041bac044166ea4cd3ac28fcbc3ae21ddb0b3da02e3c99b1d71405c69336192aad591700613371e9ad34d0658856c43b620a1704bb8283c1a1e90cd0ba6bdfd42fad90cdefa6afd343f5aff4d04fb6033726ca17d6ffa6c5a747d89bf4de054ab9a3be9b1dad0f36b9fd413eec00d0beb63d362bc216170f4b8335c13aef34d4da6876b43cdae7f50f2bb0034182d9b4d8436b9fd4182ef8150ee2b4393e69b174d7bfa8305ba69bb80d7926a0d3416ee096f5e2660d37429a167704c7877bd1a9a174d0b1b9692d76d18d4dcd26858dd2a9a5a4b5602655363b5a1e6d06778901c5a2615a311898750c195e804d6b728776c2bf61ffb48a6935a4179d914d84bc826e49281a14d840083125789a0ab104d8876dc101eaa4d4d26ac395580a1e6d0f7bb19343b8a0c774026a73d38c9b6c1b75589c9bd1f22771d33ae6693617a28a4d5db46a9362e9acee54526c76b5f019f24d848b8765c3eaeb7057f7285d343b5a08177e26f58152c09bc4dc6268767d589aec4d8436a0793589b174d0436adfd3189bff8d0436b9fd5b09aac050f36a1134106e5176c226ee135801af04cdc26f00342c9dd84d855b8b42df02a1dc50437875946415f04dd602879b42e6ef8150ee2876bce6aa804da407b5b93ff1b174d04a687535f01a1dad0f36ba215cfea08372d1991b8c3eba8f0d043a87ed5931a0cdd0bb1820041a0aa98d051b8771446260c1365e89efac10b60c5b12ee827cc3be6088b0f6585f2c1056162b0b9582a6c12b608db044d858158b1aea0d2b50954038b1b08010432b00453a720b43260b87d045ef1a98d8422b47d3931bf18d6206b2f43e31b25dd7d46b103410021f5d3df5a3f4410b60c5b04f9877cc1036171b0b758226c107a35e10ff182a8c3bfa0b210ac085d04e28a08c2fd46c7d742f26c40d641c9efad1fa26cc1042d8316c14b6165b04f9877cc2fe61ff30b0582d2c14d608eb04f585fac1036095b0f858762c2b56096b0b758226c3d161eab0fb582c2c18d6083d0ff1a783410a61d630400831257e1a15810ba085f34e28a1eed0551bf2541991bf0d840083484164243bb1cdcbf25460898f0d840087d742f268ee56206b2f44f7d68fd136608216c18b60a5b0b2d827cc3be617f30ff98222c3d9617cb0415858ac2e5608eb04f585fac1036171b054d8256c11b616cb069585bac11361eab0635b2834186eee0d041e87f8c2c6a0a750aaa856042b329e0d04298758d421a160530b4a97953419a10d9f7783294150a4a110f6687fc481399e0d846188863dc1b1f5d0bc98337412aa0a750f1a87b65d41a1d5305f1985a43f4a0d0530b488775341b1d65051b7a8362f260853664a7283610020c497206825542ec6c011053a85ae416861e3517bc856043d321ec10b02bcc44748a0cc90b16961e42cca16454206790361002ac090fae710363b8a840de8fa828dbf01b8ff565426e03611ba0cbd055e85b5c3c1e1fef580685d35dfe9b00dd7fa876b43cdaf7050b1fb00365a26240710399fb4c6ece21e70ad17bfd610daf704d7fafe1959febfb050f5b63fd610dae884fbfac21b576d1b7f5d602a07943cda3ee6f3fac2f4576d1a7f5847b87e5c16be0cf70fc78247c3ebe176f042b82dbc1432b5f50502af7d5fbea1dc552fa826bd34eaa1e0fefae79d518a9bdf597008239c3bb68df5462a876b5ac098df58ee2b5b94135db5f58e9ba17d4100a73410617697d63b8afef504d7617d773ea1dad57426e7d7580a156d0f369e2445c02a4a9720487715f9ca2ff4e8fac5d341432c1f54d3a938eb83ebbb690ed6a9d93fdeb1f93537a87db411daf6f5050c8757521ea1f26fb7af65943bb61f27050c82db42ab9a6f5ccdabeed598eadaf5050ca6bd3b5eb09cf7a3a66bd610021f5d4bdab71d539ea0919068c82c642b6e0ccf0f0085c043dba178f0b41b73d65eae69cece7af75d411ee175f0e9b8787db1ea1dad4c7a9a71c3dd2a9655a608597c185e1d65613a763d7aeea98f5ae988220c103609f304cd87a943b32e0f5487ac776dadc9e0f58fc9857ec3ff61d87047385a543aca176504dc830bc1066087906198750d9089d775f72a83055adca1ddb0bdd857ec3ff61d87062487a943b3216950eb282d9413720c2f061487ee466222b0905148784419921e510518775d63eba17930b41a25d42fba0ba30bd18583c15ba15dd06298294c2d6e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd7ad28538d195ef0aaa650497603761a06f144ffaef5d7412be9e9d059387c9c2db61ddb056d82a9d6ebbfad9484e75d763f26dc5d049285c943d9208d30bb7acd7532ba0b4d0f1b85865f4b9cb5d8b1382c9c123a175cd9aec24e42c3e08f374ae85f3c1432995d057a96ebc3bb61d3b0f9d87fec10ced55d79e082f451d39d55d846e8348c87ce1ec30b7d821f412fa083b0ea385dd332bbf0b504777a576a83e5c1f044482865a2ba88b504777457615eafe5d7d2e878dc68ca8aed2d577f976a14ec20504cd8566c173609f30ef987fcc2f96082b05358256c12d609ab752e878ddf4bb5baf0eed87cec3ff6dd9cf52ec2f4468ca5aaf0b5cb4c943b8aecd505578776d7acaa31d0e9d87fec99d60848ee2effa7411120a196c2e9517c2cbe505f0eed833ec2d4ed29d63e6a3e750fda2e016a0cae7b3b0bb0939694e9517d8f9a0d032e988206c14361e1b04f985fcc1816168b04a58202d1f3a0b4d1a3293abd15daf19d061763e763a6ef31d6e1a89e3590c1979d8fff875bc193e169f050cb77643c8e09470aa385b6c3bb617db0edd85d9c3e4e2b510add8b80416bac2412edd82123fb3b15370b0cb1763bb3b08dd23b882b6c3fb616db041d87dec3c8e1ea77ce6beb642d7a0cb9048182dd3f33b1f930fb6823b43e6e1619734eb067412b9899dbdd7b3a73e33baead770e6c6762f761ddb0aed85a9df5b2f418e0cec2c9d033b5c5d7d6c7fa7611e6e09cdf4ec8685a1aa8f6ccf4ec7e4c3eda08ed661a73a76152a93a0c74ec29e410f20b990fc875a762c326416cb4ecf5043ef5e69de61a82c9c3e4e16db0eed82b6d2139da9d8fdf8297c177ed29cd54ec237d953b0a19209c85d347f5a949ce94ec2864a8be08df6a4ebb274136e174d1fd682225db0a08aef64ef3275f89aac04e64ec8eb43c360c0b0405b9273a93b08054a4ef36b4115de49de44eb6274136efc850444b7614115dd89d9ce08776c2bb60cfb2db8722762e9a1d4d04db82f7d1152c81cc84ee027411b9e09d85b982efc3f7e8b1cc04ec33ec128e16a740ec77c77656a0b5ecf8ec2865d8c9ef1d8fff82c5c2f6e158f04a78753c119e1ecf0ae7bfeb43f1e0b6d606a8286552f1db1d8b6d85f6c154e0afb0aa3b12d3163b0a19770e7cc7619eeee1cd98ec56c43b621788c98ec776dc0222b50d18ec5aec2b7616db0bed82b6c154e0afb7d6cbc8135a3b08b10f98a547410921f8975828efbb2a3b16bb0add85b6c2fb60adb05538551df5b2c504cc8ec7ffc2abeffad0f5f724763f260d230b79820cc760a0be6c88ec2d3514d9e11d85d285b0c10f1c11d840082a05ff5a1f96df0ec20043d02ffad047b7b87752f28e1d0ec7b09b31c3bfeed50f6a1fb5e43a0b9f049b8317c3c3e08f30b419e7ed543a08055d0887f3b543bac750ea6a6d641a3df21de20ebfeb43a6ebad90fc9a58148e9e52af2f6291544f1227c390ece856759bb21ddb04198340c2d4e0c1d0b59bc814980dc41d8aeb82c3c3b7e17bf050f826dc11be881d4436720763a9ae604c40ef1fb41a0623ad040d8286c3c3609f30bf98302c2f16094b04058f4a45852d6390eed8576c19f616a77902859bc2b8a960563d671fb72c0aac04c3f6c2f44140aa3ed062f8575c161e1dbf0bdf8287c11be174d1fd6822bc1112e96cd1f6c23cd93da99ed7fd68757c3f2e08f70baf82dbd5ada165f2957946ec3bb60cfb57888229c2fb6b9ed5702ab01373db0d0374b282ae333db0b9f2d83ab1d43c3dc9edd8f696c1cccde1e1ed8f6ffeb43abe175f7836b1f3343db1e95048fbfeb414bdfeed8edab6db5e1dae6250f4a8765c16ee096f0acf87e7c105eb865052fbddb4100a0b4d0479a29b4b83e541f1a329fb7dd1aa8aed862482c0c11065d31040d8306c14361e1b04f9877cc2fe60c0b0b55879ac2eb609cb061587f2c2cd61d5b040585ae5a64a1ee505f2a79642d26e0251d3c82c8c3ca21d3304f683323e1db90a504008312411e6af6d05408778417c21d970bab82b5deada85d9040b6bdb72edaf76d731263db7f2ca3488fbb6c23742f2a1f9576b665db7cc4a1e9505bb825bc2b3e1f9f56b6ae193b6db097955b6825bca8bdab6dc5b682ddd0ad98b6d846eb98943d2a17950fca8765c2b3e1f9f5c328297c11e6f96d56b6bb5b6799a1536d6b6c2814169a1ee954b27d5b6140ae56d05a6b22d418ade56ddb829b17551ca5d30c2b6c2225c4d9f96df4b687d3c2b3e09bf71367a5b611ba1f937236b81b552f208dd713687a542f2a1f95042a8765c16ee1d8f0a9b82815ccda091f0ba6baeb4163e5bef3860aaeb55e21e66d8edaae194169ae8d506818297cba620a1b0bf98252c68cac864c536f4ad469da081b050da71b43c35e26dbcfd8340d68d9c26d840082604139effad731285e3b38db09f30bf98302c2d16094b0405a881368db9d85460c751b62f1e946dffd68273bc8dbd06d7c3687a54171e7a6efc36e804510da08dd0bca87e558bb2ffad5fd6621b6f3f6f06d8681ab39360dbffad66d6741b611ba1f937036c32f4157ac06d86318798dd8c9ffad8edaa52b37f5b0a5f3d3777eb618521dbb05dd85b6c13b616bb055d87c258481d7ad8aa5a281418160b5b15e671eb610020c49647285a243de215f13e737aeb6140af484d5d6c2c9c2e4e16db04ed85d9c118e1f937ed68788c10661fed5cb27f6b6189a1f8d0ee8981ec185217910586736b63ffe0b0f0aeb85efc3b7e1ebf4756826dc2c3299ad30c3b9ed41a06dce4ccd6c31b515b20d0311d68206c14361e1b04f985fcc1816178b04a58202c7a522c295756ae1d5695a166ed756cb805983208e6c756c2f44140a174d7a4282f7c11120a194556832545c0208e70eeda861518321dad0681bf5e3155bf4ad3b968340ddb0a1e6d460c8776c2f76167b0ec3bb2b43ecae4cd06147b2b62d2a47210ed285674c491f4ad8ed6bb613695b15c56be6b3243295b08010fae87ffc11e616834d968786412320d19058c8785c1a2e15b705db85a3c3d1e1d8f0f278553c169e174f066782b3c3c02) (ReplayFast.packedGroup 6 0xb483846e87e4c3ffe0cbd0ae985afd56fadbfcfc41c23743f261fff5041832f4157a09d30ae982b3c2f3e16bf6dfe8e22556f9a083846e87e4c3ffebb030f9e822f417a617d3066b8283c2e9e099f065f8e22414320b5f05b6a55f5656a0af562de6ec0fa0061db55401baff51606cb0385c7bbc7316071fff718187a54113eab7d054f78c0e3ffe83036181c7ddd0ff983038fffb600de67a1dad05b685fdc13de096d0f5f87f7c11e6f2036a0187ffd820617af0ee288c4cf7d64b330f92876647e5ee6030eed8270c2bf61ffb0551826e43a860878e081c7e4c3d4a46211f97b980d280696550eed829cc2bf61ffb0ec3820cc1372d2dcf301c7a943b3246211f97a59543bb615fb0ffd8271c137208797101af593e4071fff0b6f82d35af5aa57cf101c7e4dc23acab50f0682e4410660c290bce829343f1a09d104ba855052d3a0ab8ea01fcb75928994038f5291885b2ca1ddb0afd87fec3b0e89b4ec01c7ffc3beec37d049f6a00e3ffe1e190ec78793d56fa154ee801c2005400609816a366800e3ffeebfd7dfe87a542eee0b8f0ab78227c153e1e1f2d83828644e9208f36caa877142d5e804d44ba61ff70efa169efdfefbc747112f5fcedfec5e7c71121f5ef5fec7f24172eff7ce5fec76b58e798bfdd1fe876d42e1e0b0f49fee64743f7eb9fcd1fec575c161eef1d5efe7f7f62c3ecdfcdefec5c3c3e7e161f76fec7ffc3d7ecdfdba77b6a731bfb979d7fae7d7f63ffe155f048f82d7c12be0cf70fafa87f30bfb1fc9066bbfdf373fbc1fd048f82d7c2ede095f0fc787e5d43fa0a050e9b85865d5faac04d0fefabf5aeb9c1fdffd6b9fd51dfafcfd5442820dc102ee8850f9ba6bf31dfb174d5b82bbc75f5fa1d6f064f8767dd5fa0a1956027ebf6177e161f0f9fa6bf7a53aeafd8ed6bcbf595fb0b6f7fd68287be5fbd4fd040282815f9fac2fd0bb7af3f385fb8ad90f1baf3f3f9fb81e5048f6f3f7d9fa8ad90fc7b33f3d9fb1d377fd6826db99fb1619456c830bd499aba10ea7efa3f411ee091f0bb787e3c3abe1f970444aaa7411e6c7ccf47effeb521fa1757687e82f442e9ab2b8e87ee2b64196d90fd85878575dde3aa1ed0b0faaa73fefb1fff05208590416aeef7dc7beabdf76efa0b6d042b63df76efac73d042b6ddf7ff5a1dd6ebbec5e5c3eee1d9f042f8247d0efb0b6d4bce7edf71afacb7d05e48283dd6fb0cf755bec2db58e79cb7de9be8257c11be95bd63e674df73afa837d0e9f85cfd86fb0b6d7fae60df616daeebd050cb75f7f60ac5bccebec7f2419ae09d705b6bccf31afb08f30b878775ce9de957df75eb7af5fd39a57d8fff832fc2d7e0b5705fb85fdc3a9e09ef0b4f824fc3d7e08f34c8eaca85cb7a1fff0ed6825b43fbe231358a085ebc182a1ee505f2aeef43ffed965796e8776d928a1f3b0afd87fec2c0e1d870bf3b1ef4116e89b50f52876643e2ac07d04bc877642e7208fb04ed85c1d28fa15a304d185d0c13864cd30ffc87a4c3ba215d104b1a63943f09947d8fae85e4c1336159b0bcd827cc3be60c0b04458206c12b61f5b04c5a0415a70a1d530f8e82f8cdff62be4e03ec5e4c3ffe0d230497826e5840ad2dd04cd8566c2de609f30ef9826cc12b61f5b40828754b8f7b1fff59de8e334125dbbbd8bc9b2a4585bac1050acd8754c3be61f5b40826cef61892179361028266c2b3609f30ef98256c3eb681050ea987f0c17c6412b0f8e97c4419920a291312656f63f8aa704f2dee64743b6aa1bce2dec23743f2691bd0b9e8590c3c8609430aa1824f43ea60ad305afbdaf4156d91bdffaeb1cf43ebda1bd8fff832fc2d7e093f799e8557bbd7b1d3f0b9fbfd73dd7b1fff04f785fbc183ee6dcfb5ec2f45223a0b4d053f82225d57a346504a5b5eb42fe60a1b2e9882efbd57b0bbf739ebfcf43e2a0c95705e82cbd057a1ddb37588340d697982bd8e9d87fec2c0e0879053ca3a743bf21f29059ca31941091b4bd84dd8771c184e0b674b9e821243f120893745e83334b4fed460f45edbabdce0a670905b882eedbf5a09db05038ae7bc17b541f2e0f9fb7d15da9a64ff9ed0c24ada6f4a51721876ec2f7616db0eed85aec3c8e47bb65ae65cf63bb23020f39ec7714aea6086ee39ec23743f261fff799e8318c3cc61dd304eb8343d3e3a16bef99ec7ffd867a08250f4b825ddadba1eeee19ec7ffdda7a1ed704878207dadba0abef69ec7ffdaa7a08d7060782fbdadba08beea9ec7ffd827a0b73047987855d27a169704cb855ddcdba09eef49ed23ac2e1e09cf509eb44f418be913ce89ec5785dc39913d8eeb82c3db539a13d8eeba2673827b1fff761e82014140ac63d05ab85fdc13de08b70497a5b743bb61f3b0bddb106501d27932e31eea8f410220c110f8b8305c1662b4610f9d6a8f7447ab23d0b0c85f5d7d39b23df312821dc2fae9ce52a0d688f63f260925069285c942aee1e376b4e85f3bd87b1fff521e82044142217c905ab828654fba94d54e6a690f63ffe86dd6fee82fdc2fee154f04f782a7d2dba1ddb0f9d85eec3ffe1ebf515a87ffc2dbec945568e822dc169aacdcefeeedb742b621db10ee485e042d92bbdd0b7bacc742d76db1d0add69f76917e0cfb04a385a9d8969bbdd857a82865e7ba2e010bb385b6c2d76b31cf9eeed7743b1216bb0f5d826ec2b7616db04ed8776c2fb61efb0553854ec2ff61fa7057dbeb652aa9b5ddc0eeba7743bb616a77d6c82374188e09473b6085dd42efa17d4f4eec7e4c3e7615fb0ffd8249c56a249af1c66826e4d9d60cb338a060777263a08dd067d8251c2d4efad905ba85dd419721ed5436c6db77cdbad6ddc4ceb98932dbb15db556e79b763cee1e8f0ab7bfd730dbb1fff050b85a5c3aae899d2123bb87355bb16a75bae72b763fb692b56a527cb762f76a6550fdd74b763f261d9944da85ccc10f1c2dd84ad8756c13e617f304cd8286cba62ca90d66ec7ffd223aad6d7c6e877142f5ed965518e8776c2f76c94514667e37711bab8dde4a285eec3f761ddb0bed85a9d1ca988dd8fffa03750772))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe4e3040285c5d05c61f97608eb36b305c71db5639e7f38e180a098367d17738f2e46095ece71c7d7c3a6e16196671d861ddc398ce38fff8555c3bee093f0b9fb938fb1c61e4f044f8327c2a7e0b3f6b917638e1002c8e304c08763dca45c8e38faeb038c2fba1f9f507185d7dff5a17bed071c76d556f9c0e38400bbd8c15021d976591bfeb42badef638faea5d8c3bba159f6bb1bfeb43b7dd763d5be8757b2ec7db630ab7875bd76c6176f05b6bbaf376c7ffad0b0f76d8f26c61db569b1bcd8dff5a0a5f654e7cd8e3d2aaa85483174d8f7c3a0b0ec9b1e8d8c16eea4a2d1b1e3f0d60c60d0342218787daeba1dad0444ab154143208df3e77823cc16061e83040d8306c143609f30ef985fcc2d1608ab0b558272c1856094b0fe5a918dd9fa346567318b8042ece08e7067385b6c3bb617db0fbd85a9d73d9ce63d93187e4c185e8c190eed85eec11cee84330b487e943aca08e50fb2826bc10660c290ee2830cc145241a0d931c25e5e8c61ea50eccb82944fce20412310a87843bb60c290bc8859ec3e4e08e73e007d18e3b8a09af0b5cb63d411469e58d231ea18c5c021767047385b6c3bb61f7b0aed96dc350c7ba110f52876644fcef074d831f3e8d08861e1ec831c787c18be08f35351877142d5e0a194026abe8d2f6a0936d7d1c5d3512e9cfa38fffa17f58d46bba306588285c176e17f70507b0c8df747c8a3067b6ee8e3ffeaba34dd1c763c3c9ed522d5d1c23743ffebda30b9e87cf43eae080f065f82addfb46cf2305af7f68e3b6aae82ded1c7ffdcb4616bf0eab82fdc2d3e991d0eda87ffc3d7ead2353517968f934609570afb8327c2e7ea9a30ed6ae7f43b6a9bc2d4d1e5c8dfeb9c9a3f8d182dddc945f1a3d751b868dcd4691a3ffd6a8c8bc34716970ecb85b5d6e0a081705a685d3418aee2410fcb6ba8e3b5ab6a30b6b82db573f9b6a3f351876d5ff5a93fcf351e110debf9a6a38479a308b8d470bd16651823cc2e1e92a304e7a2b643b5a48eb05878575c2c3e1f3f6d4e64a8e3ffedca30eab82fdc2a9e09ef049fbb7f3b94709cf0aeb82c3c3e7efdfce651c7ffd09460b770afb82fdc101ee4a3e251a928f56fa08f6e251ffeb4161d84a38fffa228c12820bc90bfb8283dd6fac8a3ffd685c3b114708dd0fc987ffd1e46173d0f9e82f4c2e9e0cbf0b0cb3c8c16becd2305df85f15b385cf23ffd682efb1e47e7230f278327dae479bc34b91ffeb43e7de7238fffb348d76461d8f72918553b764783230b0cbcc8c3b2e8b236591eadf43f2d8b23f654a5bc3e647c3237afebfeb527fa1dad5191c587db539c3238edaa110b06471fff0b5f85a7d323a1db52475ab48e2f8a81c2e691c7ffd8a46f1230ec7b548e2a9e174f7291e51b556fa178ee291c20043ffe08810b4b8765c3aae1f576311bfeb556fac11cf891e848c16ee1d6f0ecfa308d8c45a1238fffbb88c3b5a8bfd6611a308c16da0bf6f711ed88c101e0b0f7fd6b1cf59845b623c61182efc161ecb030b0fb188e3ffefc230b0c8297d14460acf0bcfa2ff43b5acff4c511c575c18bee22304e7babf5b539e2238eda8273d1bfa1dad45fe7f08e2a9e0a9f0b4fa647517fa1db565fe7308f7c3a8c238fffac08c3d2a17770ab78227c153e099f0bcfbc08c2c3288230edab208c3b5afc4ce411fbb94f0758823d5be8787be047d955049b6c08fff5a8fc3049ca008c141eabc305af6008e3ffe9fc30aaf8257d6f859fc38fffa110c2fee093f6be163f0e3ffed77d0b4f6df0e1112a7f4ebe1c7ffc1272c73d4ae1a110c3b5a09ef04b6b6b0c3fbd9bc38b9fbbb0c12bdabc38fffb770d278617830a9faadf4117d93c38fffb370c2b2e1d770f3782a7c133e8442eee1c7ffc167e15bf55be82afb9b871fff4ae1a070c197e0a196ce16570e3f261fff04e985b5c3c1e1fef422185afbb3871f930fffa070c17a617d30fab8203c3bde0cbf05b6acad5fd3a0af56ebe6070e3ffeeec3639e82db413de8ec2f761c255c2bee16ef6c0163b0e3ffec73d0ed682db412da1d5705fb87bbc3d7e1fdf0479b6b0f4886b8dd462182f443ffe0d05796ea59543b321ea51f978776c3a76167b0afd87fec2c0e1d8704e3bb50c1a065d31058182ae410360c1b050d87dec11f60afb04f9877cc2fe616db04ed85f6c10b6175b04e5830ac12961fcb0ead82b6c3c0e17070add8d1942d72bd4344daaea643e2afb434b21824bc1372df834f2c87ee410f209c371017ed0e2f261f930fff85b7c169affc505f2a04143aa609b3041982ccc2e661f850f3c85dc43ae21f90dea1c7ffc2f5e1dc56a217b50e3f26f2036121b2b75f2861695047287d9410660c290f0e85e44b7e1f943840087ffc3e2ad6430bd7877141826231365e88216c14b6c69504f985fcc2c56172b04f585fac3d5616054b218256417b2ae550aa0a9794cc0dd6438eeca590e2e721f7b047d85b6c13b60aa7061d8269df5b208dd0fc9bf10c3ff21e230b11820cc2d7a0b330b99bcad384871fff52c1824bbf8871dd10ae8830a42a8298e50bc885b547d718c438fff822dde5bae442ea21c7ffd6a8a17aef221d4d3cbe21a443859da0674eb61844385b6a360d9b06c73d044fb960bd0870bc5462a974c410360a1b0b0d827cc2fe61ff30565824ac10b61d5b0f15a7a93bf0708dd0fc987ffd6f060cbd0ae9aadf42d7db7838fc987ffd5b060b570bfb827bc2d3e093f50deb500dff8a1d990f5291884169a96551f9785b7c3bb6e6030afd87fec1372cab5708e830a410660a7328e96b60f1b06d582e6c1c7f2556f98d838bcb87ddc10be877ceac1eadf42aaee5838b9fb600b4b0708017c4187b943bca08650f32bc60c1302174f4a36aa00c2f1df183e8c1b655418bdd183846e87ffd0bfaef1d1c44ada0c2e7a1f3d0507832fc16beae83c74182db565698e83857a82d35f6f9b6838fffad20df7fac3030fffb6a0c179217f77faa85c3bb50717930fc987ffd47fad803799e876b416da096d04f7bc80c2f5e1fdf47e88216c13e6095b0ea9830cda806e6034a01829cd9239) (ReplayFast.packedGroup 4 0xc713ed89855bc2f3e652f727176c4f862616970b6bb938c100a0a050b8b8205c2c32a3137189c76d560d9a313fa8987e5b8627d513060fb938c100a0a050be7878dc2c32bb630bb7bd44f4886cadd25607544e16da0a1974898757c3ebea363040282814185e7341767e7a44fff5a1fbf6a4eb938b122708dd0fff85cf42f06099f0adf832fc16dab9fd05b682efc2d060b5ecf09c23743f261fff5371b404c2e7a1f3d045e85e0c2c861e430aa182f4c2fa60cd705078267c2b7e0cbf050cb084c140ae2136791b370c16bde213fe71a4475be39c213855bb3c8c16beb2b5057a824e5b86acdc3040282cbcf5ce4ac13a588776c1676173b045d9eedc13760c4704a385b6c13b617db0edd85fec3c4e0b8744f07404e3ffecfe30aab877dc129e089f064f824fc2e7e8ce30502be675b9c5cfe3e581b9f8c128217776451b1cf419ede7e38fffaef8c153e169f72de7ef8e3b6a991cddf1f178d1bc68be30bcf824dc140ae4e2c5f1c23743f26bde3065e8768c3ba609bf0f5b8281583c691bcdef1f938c140a15370f1ba678d8e7a1d36c6f1c2e5c11ae1ed7060b828156efa8443042b7178e17a2161974f185904172eef7cccf1c76d5cdc5e9e3846ea078c3d2a17950fca875bc2b3e1f9f042fbf67583c7ffad489e6078f05c69ee30ab785e7d99c59ee3c77182fbc103e91a30bb763b8e11ba1f936036b938d39c6e6e3ffd6b52734dc708010fff82a042bc20a17048b85a5c3b2e09570eab87d5c2dae)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xfd938400831243ffe89930f40832c43e9216170edb879dc16ee15f705fb8203c3c1ee4e30402828143f6e0bd7718985865ea2608f6c4c9c7ffdfd26098f0f37825bc2dde1eef0ef7a838d95f9fe93cf09876b596061fff474982e5d5efa0b56c749c7ffdcd2617770bfb82db5f745e6938fffb4a4c113e0c9f049f874fc2e7e8ce30402828143c5e1f370b0cbd44db9c5d2938fffb0a4c2d3e0b6d50f670a4e3eba17930fffa244d91261da305d185e8c10c6081f0aee82afdc9c608050602828143c2a09e5040a85cbc2d6e161965ac8564c2f7dc8938fffb1c4c117e16bf04f782a7c3ffe09397df18557c3ffe81c3040282815ee26092f045ba910c7199f7138fff82014140a092f045bac6758831) (ReplayFast.packedGroup 0 0x20043ffefd9304c0878653745))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 86 ||| pos 88 ||| neg 90 ||| pos 92 ||| neg 96 ||| neg 103 ||| pos 104 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 86 ||| pos 88 ||| neg 90 ||| pos 92 ||| neg 96 ||| neg 103 ||| pos 104 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 86 ||| pos 88 ||| neg 90 ||| pos 92 ||| neg 96 ||| neg 103 ||| pos 104 ||| pos 124)) (b22 : f 22 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b65 : f 65 = true) (b68 : f 68 = false) (b76 : f 76 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b86 : f 86 = true) (b88 : f 88 = false) (b90 : f 90 = true) (b92 : f 92 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 65, 85, 90, 113, 131, 136, 153, 155, 169, 173, 176, 181, 184, 193, 207, 208, 248] := by
    by_contra hno
    have : (pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 86 ||| pos 88 ||| neg 90 ||| pos 92 ||| neg 96 ||| neg 103 ||| pos 104 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 131 ||| 2 ^ 136 ||| 2 ^ 153 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 173 ||| 2 ^ 176 ||| 2 ^ 181 ||| 2 ^ 184 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 248).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h173 : (2 ^ 173 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h176 : (2 ^ 176 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h65, h85, h90, h113, h131, h136, h153, h155, h169, h173, h176, h181, h184, h193, h207, h208, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R4.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L2Data.link m sz extraU0 extraU1)
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b22 b32 b42 b45 b56 b65 b68 b76 b77 b84 b86 b88 b90 b92 b96 b103 b104 b124


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x325065f412f802fb0f3e024a8225039f7004a0f8a83c5019f61b140b15018ae0d141a7d028a0c8ac14f8122a027c1c7dc3c281c2a06140215831f011f4382bc1828082a0814001587f903f940fc810fb801f06f9417c807cb06f202f2867970fde04f2807907b960ee406e50d72c15c81f7a02e41ce581ef06ef419cbe04e418e504720fb2c17781eca07641b65c16c806ca1d640d65876f0159432cb8259005943cc8337b04de00de819961ebc1a65075e035ec3578157a0a65e1cbc046504320032c19780f4a04bc07fdc1748074a1da40da5816906ff417fb80ff077f43348134b00d20f5283a9618bc08bd03520d52c0548394a0ca5f81290629411481e7b039e0f9283c902cf703920d9282c900c96052409250f12e0e24033d0e9e0312c3448144a02241c25c0848104a00241fc583f101f14378bc1788078a1dc40dc58171067141388038b87b103b140d88358b069e01628331702620c628231003161f4407450da2c1688327a03441d45835101514328be094401450f220722c0c88148a02440c45c0888127a013c0845801107e141f0b81e106e143c78070b0ec206c2816160e3c198504c200c2c3d081d0a0685e1a8402850e420642c3478147a08841f05c1e080e0a0b040305874103414387b800f064141bf83fbb07ee0482878160e04060502020402c17b81bba0005fc3ff01ff205dc09dd81fe06fe417f007f3877e037e40bf033f304fc057c80be70c6e0e7c8237033e604f818f9047c03aee00f81b5d0fbc07bcc0ef016f2035de1d5c0d5d0ebc06bcc0af032f201781e79c1cf00cf21a781fb983ee01ee4377382ee005743b700b730cdc00dc87ae60eb81ab9055c015cc3970317208b9f005c0f9c83ce01ce60b380a5d012e069ce05381939009c0f1cc1c700c721a39c147038720c380439800e07f641fb303ec0dec82f600f661dd805d90cecf04ec00ec821707b660ed8005d036c0fcee1ad80ad903ce016cc39b019b204d9c11b001b20f58075982e706d6416b301ce01ac875603566059c05590cacfc02b03cb20e58065986960296404b0333b87a703a7418b0393b044e022c821670f8e0fcc81e602c760d1c051d0dcc05cce03981d9906cc02ccc333013321e99e1c1c0e99034c0d4cc15300532041c1c99c193009320898009987c603c640e3386c602c643a300a33048c008c878660e1806190d0c0e0cc183008320819f000c0ff483fa077b607e80ded06f404f6e05e801ed04f400f4c3dd01dd206e9c35d015d20aec1ced833a013b409d30c760476803b023a600e81f690eb4f06b402b4865a06db60d6c056d07d403d4e196c096d0dd405d4c02d81352026dc03503d520ea806a986aa02aa405530e540654812a062a608a81f290236ff07940d9482ca03eb6032807ad0e940694e0528192904940094c3c501c520629c0bf833fa1bac1c29830a010a41050005387f203f240f9037930ee406e482eb7827203b243b5805930e64066481320232700d60fa483d201d261b480b4901a4e1d480d4902a40ca4c12903c920e49869201ab4355838930624022482127c055800921f880cad83e201e243710171380e2062b41158015b0f96079681cb70d9606c4816206626098801890596c1a580a5a09fc0e8981a206a241513c051039120c8804898222064b41258025b878b002243e101e1303840d8482c27018406848142068b6090801090f04c1c100c120a08020987f3030240813f0404000481fc06f361df00dcd02e60ce6e05f019f1037800e6c05e039e20cf1c09e031e20ecc0f7182b301dc436e016e380dc0733419983ae306b802b8865c7825c0233402e03ce307380338869c03d370da6053880d3075361c700d4d0638e054c047104380fd8c1f60349a03b1876c036c40b60336304d80f5881ac7c3560089a02b0004d832c07e3431601f1b81e3022c401601e630d98059880cc70e980698864c024c6198c098d0098c3d181c6206301a31828c008c43863c18600862028c003187f403f440fa037a382f400f443ba01ba302e80ce8807470e46064683b401b461ad0008d0568c39a019a2030c04d186340234401a3f87d4034341ea00ea30c86048682d40354702a8070682540283601501e510606e040c0e5103280d28c101814a21c5007f5c17e83bea0df404518214001443723c33e8172203900d91807f027d43de835eb8664033d409e813230f48074881a470d48054880a4002461f1000f50708c0c2034220a1002118704030440823e1974097504080008c3fc01fc207e01be1c3ce807c20e740675821d001d41bc38178067840f683b6b06da037086b860ce004e10c7002dac06c03ac20d61e0560196104b000b0c3cc01cc2066002b5c04c038c20c600461801807e841f43812d07cd40f403743079a02d0806861ea00ea1059a0350c3540066a0aa1f834d00a843940194302500c50802803c870390071a86c8018d60b2003210e90e0d2005210c9007eac02403c4206201a21c3ba8144202201c218308010841043c00403f820fc007c186f002f0403a81b838170067043da81dab04e00f6083b0703600d6082b000b061cd41cc1066ac0980318208c000c187d003d040e83e1b400d410ca000a0c3c801c8206401a41c048038820c4004418210001040aab83e00055437000cab05c001c0876060d800c5502c0042ac330013020181e1e800e810fca0340c3500150202801c81c190009020880008187c003c040e0386c002c043200020304ca00ca878061e941a010600034ac0800052a0801ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7b02438262428020d4d07e646a561c5a1d150bf283db41f4e08b7069f826bc1d7e19f90f72474561c460bf5020682a9c1c6e099f049f82abc197e0d95077a83eec3fcb0d6b096045f9623ca10e50ed2826dc1e7e1e6506df4479616be1ca48f72c38b41eda08ed069f826bc1d7e0e7109324439612ce0f270ae282b1a36cb046b06ed44d961f56096b0235835ac13d61a808f32c36bc1ce219f90932c71e435b11c658716812a41b2e0e7704fb837dc1dea1741070c47696394a18a50718824c4086e044d077a84a962ac20cf08e52c34bc2b8a0a9e8c52c388c278a10250ea2850041cc60b0d077a812bc11f209e30fec83a1c1312046b020282ec4373110258711847e43a8a1bc585868398a278b0e3f0797857161dea044d073887b162ac20af08b62c1004297209988962c28b414460a3d071e8100a218b0a43055a47d1623e209028ba2c3c6431920fdd077647516160e04870235835ac13d6096b04e8849161bc20a408e22c2f741dd9144584a683f32308b046b05834411622d204228fc2c1004145a0a23024082e4c38d20f93051e838f4179604028d42c3eac12d6046b06b5825ec090e12608f82c288c1d460ec305558294c1c5515058768840e408f51105820a87bc412051605851182df437221c058d6883a8a280b0473022586e4413311ff987c982f2a2ff30a2d07f682fb43bf304230fc48240a33f304050b5c447e632620d6b04b5829041bc209d104f583fac08d60b6b058383dec3c6113798d3c8294c1a5611c88cbcc35ac3b4111798768827441f2213688d3cc2d2c39711279856c832e238f30be106f086564080a0989078d82a6c08d60d6b04f5825ac1da20d91052045ae61e1209710cac44ae61c4a04808e5cc290c083914b9849083a6231730a2d06e9811cc08960bad0dc8826641d320d6907ce812441f861f890eb4448e60932092b07c982eca30730ed1081cc11ac13d51fd9871183c6c1d36046b047583a1c150e1401073182c3413c51ad984e8827ac1bd6046b073583c6c1776098907868295226b30d6307b183cd22ab31f3106f5465663732046b04f5827441da20de107c88364413120a41054d835ac12d51b99878d8366c1312159986a683e4408511199848983a8a3d330a2305c98394c1f260953049586c641d561e688f8cc3a8c1a8609128d8cc28b41796092b020183a741f85111987c9812aa3c330a2305e5810ac1f260953025582cac1d460d4307e145fa614460b93072983e4c12a60bcb049583aac08060fc305f183a8a39d30ea307a9826aa31d31d690248846c23ed304230bb4c37b417591b69846a82e5226d30be104c4475a61efa0bd50701465a614860bac88b4c3e0c1d451e6987e18108c1a86126986b183a8a38d30a2d051182e4c1ca60b5307c98254c1ea60bcb049583aac1296042305d6837b417061ca9820182df41d4518a985c183a8a21530e2d0a68833f437111b2987c98254c089604ab021587d4222530e2d07b2826841eba0dd48914c38b4163a1ec88a14c28b415ea04150579837cc1f260d53022583cac175a11c985218108a3d930f1d04f145b261dfa0dd5058982a841aea08e48c64c38b41e320b5d070c45d261c6a19488da4c388c161a0ae3052a4552608960bac8ca4c5044312215910b24c10cc1c660f9307a98112c09560a2b0fa847e2639e20b2a8bc4c230c17591b89846e82c4a27130a2505d64762623120d2a8ac4c3e4c1255198987e58462614a60a8a8f44c3c941aca0a148d44c3fac38e20b6b058683dec08591089879082bc23e13042d0586863c236130d6b068d44c261c460fab04b5811ac1ad6097b024384cc432611209871183c6c1d36046b0475828ec12f60a8704a2810b41f9a0b0d0b98447c61fca1ef182158254c13e51af185d684bc6157a09028e78c254c085514f18cd08262231e3094d0731443c61c460a9b071d82dec090e193104c483f341f920b4d04a2869c61dc60e628938c2f841f1d1c718711827ac1fd6046b05b583c6c160e0f7b04c48398c169a0fcc88d8c126413311eb186b582faa2d630e2d0562827141e3e0f0d021685b4417291f31873582eea2e630d13073146cc61ad60b7a8998c3f34161a153185a68398a32630b7b0243878c62802042c8b18c11ac1ab51a318716812a4168e0d9706bb837dc28420e190de8c35ac1cb513d18200827c409020b090690828a41ea116d18aa882eea35a30e4b04a983aaa39a3046b04bd45346129a0cfd06ea443461bf20e988fa8c618432a117518200836842741135185bd835ac214115518735835ea32a30a2d0511871441c7a1b910e3083a8a38a30a2d05118280c1c060a3d0bc8c2a4c1d451b9185168288c1c7a14e08ac8c100413e216110240838441b420f510bb0838a41611189185168288c17260e5305a983e4c12a60f5305e583aac12961ee08b08c27c41f4213610bb082c2228230a2d0511824cc16660f3307c98254c1ea60bcb0725826ac3dc31861075182a4c38c20e030a70c25f4175918e186a683c3413111f61878d826222ec30a29068883d4226c30e290470823422ac30e1b068d811ac1ad60b0705bd8498628020fcc8e30c2a4c197a09028c30c124c16fa0e028fd0c3ac4148117a187d082494082913a187d0812023b430beb0b60827423343046b078d446860902094b07a982d4a35430e2d06f482d7414820ac1078c442861a360e5b0e9083bc415820e188e90c25ac1a360a41023882bc23c430beb054d82dec378112218960835ac28430beb054d82dec090e14010de0c27441da20fcd021682f24129209888f60c1014131116c185f085a0235830d1d070c44b0612d60d1b057883bc408e21f418558829022e830a5b04ad811ac16d60f1b058d8262417620af08b20c38b412d60e5b066d8276c15f60e19078c82d741dda0e1d021c8376415620f590774829022d030beb0d40c2a6c25030ed10e40c3e4413111481871682ea41f520eed067d82bec1df6046b06b5823ac13d60a9b07b583b442403098907488290228030e2304c98364c1cc5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b1b8dd6864c226370d4904a24746e1206042307e182f8c24d11e1b871183bd422a60a41045883bc433a60e1b0ab08123408d60a4d0a91477ae1eca0be905288268223d70beb054d8688a2dd7094d058946bae1da209d104c882e4427b918eb8768827441e420cc1052046dae1d72044305bc823622ad70ea30cb5c2df421a1116b875e83b823cd70ed104e88364413c20a408e35c2bc41de20db10fa0441ae14460aa306d382cdc258a042b0c658254c1f420e2504f98105235570a2d055a82f0c144a17888c55c28b416860a7d0bb482f0a3657042b09258254c16861bc28c95c28b414461ff30dc583a8c1f061c6105e1860ae1d3a0bac8815c28b414460fc3021182f8c1d3a0f8306f68592a23970401049582cac1e560f9304a98354c23e518cb820082f2c08560a2b07c98254c1ea60b930499827cc1c6612f28b25c3a8c35a20bac8925c288c1796042b07c98254c09560b2b082246e2e09560eab07c98254c15e60e530cf947a2e1796042b07c98254c172609f30cf94622e145a0b9305a983e4c1ea60af305e58252c1bca090305f682eb22c170a2d0eb983f0c084608c3052182eb43fe7044b04a583e4c1ea60af305a9867ce2ea2136288f9c2e4c12660a3306f984bce09021751082a83f941a420f508fb9c24ac36520b2a8db9c2ae415860fc28eb9c24ac1e560f9306a982e4c08960df30ba88498a38e70ed1022c861ce2c6209ea8839c378408aa155904e846ece1da209eb023583eac1b360a4106d8810a22d6710f106b58346c15e20dc904e483f34128a08fb0475834ea2667093b05b583faa2a670e2d048a858cc143a0eec8b19c38b4142a0d5d048a470ce11ea0ade8a19c3eac12d6046b06b58386c12f60a9b077887f8c085919d3877886c2432611ed386fa82e3a2da709e90d8e82c6225a709e1045882744278609eb05f583bd408d60d6b020d8346c1ae208f088a9c388c12d61a8506b582934153604870c9886eb413111f93823082e843f8613938200811842825159386ee86522332709f1051183ee4143e0e9305c244a4e274604808e49c38d4123d149387558648a31270b93072982d4c1f26095307a982f2c1d56094b0c9186bc23c270a2d02198768c1f260abd0aa44504e174204808c09c2e4c1f2608d28ff1c3924131117e387a986f8e12960bac89f1c389408291de3851687e8c3246041507f28240c17da10628971c25141476093b023582dac2fba0feb04e846d8e14ca048089b1c1004082a0fe509318389414ca11a08b31c2fb4133a0bac8931c28b4082a0fe505128418e08ca0bac8fd1c28b413ba0edd05d644e8e14220b088ed1c10cc1c660f9307a9812ac145613228d51c38b409520aa9070c4528e22320af28c51c2c441ea110a387c98294c09560fcb0991c648c12051d2386b58121a2a470b0707314648e144604930bc84788e11d20d988b11c3e9409011a2384c482e441da11c23821e82c6228471421050a835ac15751fc38f4c87e122f871f0907e646f0e16560fc289e1c3bc4361214208ae1c293c238519c385de83652238712c30d6185774119d1ac387498233a25870e2d06d7838bc135e1efd06c883b4413d60deb05f583fac08d60e6b06b582dac15d60f1b046d826ec08f60cfb05838266c1db60e07068d8396c1ef60f590a008640c09420db105508600c1c320b1904c482f841f520f150776839741da919038478832c413121b9906a683e14225214810b204600e09420f7106d88386413120fa907bc871b417b2048d072147bf61c4619bd078483e441a9a136507688290413d60beb055882ea408d60d6b0b2082e6c1176047b058382e1c1a360e5b052283e1411f208f1070c863241cc616c9020c466f63a7a09d104f582fac08d60d6b07d58106c1e360d1b0520835c4131208b10478474f62fba046b070d860f411e20d71050d839ac14d6049b09ee460f619820cb10feec4d94148117dd87d583c6c27bb0a4104f0826222bbb0e2d071186e7415060e8304c183e8c38ba11d506b582fac153609d1076883e44131209e1022483de414820bd907d5811ac15b51c5d8238836441dd20ed1065c86d9413d51b9d87478407408e21f1d06c88334413d60beb0235835ac1e360d1b0478832c422391f1d86c88687426391b1d84ae832e2263b0ed104f5811ac1e36111d8f6086e623c3b0fe907b282682343b044904788346c1ad6181d85f583b42203b0b8f06ee84eb22fdb09d104f5837ac1fd6046b073582dac1f560f1b06cd82c1c1336093b07bd829042802156d04c481014176215988ab6c388c11621c6d06a481234128a0a050731471b61c460b4905e6833e431e11fad853482a941b811bad82468398a275b11d506b582fac15360e3b073d82dec080e048706c383b4413a20d4f0a00844b4091e0b9107fc826241ef209448896c28b41cb20fb705a787f341f3e0f2d0be6460b61d160953070547f36151e1ccc8be6c72041c460f7904a2828141cc61b4d06c18263c151e138c8966c7fe412051ccd8fba8253c1c46138d06c1873d4369b0e2d06fe823e4128a040504c482f8413c2094905208278c1f560fbd023583ea4143a0a5b078c44e36145a0e2d051184bd412c608f90b0282514080a098905f08278419620a4107d583dac08d608eb070d8296c1df608f1059c838641f520eed054e82eb408960e4b07c98254c1796092b07558380c17860ea3021a82d0c278912f58711873d61cc60a0504a283de439011f758516838b41a5a09ed052182894256a0989020282ec41792094505e6823e4151a0de1052083eac1ed6046b04758386c14b60efb047883bb41db218c8895ac38b414460e2304f083de41482094507d583dac140a046b04758398c14b60efb04b183bb4319209a90cea840d6083a0d4b05a583e4c14a604ab07e5872a233ab0abd0938447561c5a0dfd04b58346c1cb609db06fd8290417520ab1078c863241c3208f1021e834e422ab0e1d07ec479561c460bf507fa8267c155e09cd0d9884b0220ab09f10714828a416111b958960835ac1536) (ReplayFast.packedGroup 6 0xea30e5382f8c14260413074282ae41cea0ac90584836243ffe0ce7054b83c5c1c2e0ee7077a86e52738309f105118248c12c60d631c0086d6c178604990db983c1412860a99047e83e3c1aaa098d074682c241b120ae706a78cd0414ee1aa30de8847aa66831d4507a78388c1cc62941048282814199d29418d6d82c4c08d60f8704f5839ac13a20a6b09224a90639de37811ac048906145a0a2304ce83a7414fa0fe50751837cc1ac60d53079582f0a6f0304ab075583e4c12a60af305e58392c5b03158f07014d606145a0a23194083f9415e60df30cb783e4c1aa6044b079584f7c175932818200828b461020e6504ce865bc3fde12b9020a4c20608020a2d05d68112c14960e4b04a583e4c14a6095307a9810cc15e60bcb0495832cc16660b53020a84d8c1c060dc505e28389409020bc10590834843efe1fff1c00c288c12461b5b055c870ba3fff09f105118729c1d460e85078282ae41bc60be3020982f0c15920d8305848362422761a948fbfc40ac1d0a0ab907a882a5c1e2e0e170ae283b9a3cff0a2d0e8f8240c17960fcb021583e4c14a609530499822cc17e60b0b07c58112c1e9604ab05d58282c15160b8b05a5836ac13e60b2b0e9f810543dde13888e9fc1004145a0a230f2f83794178a0e2505128345409020bad07e081084144211df09efc29f41d3a0ea30cefc3e0c178511df84f88288c1ffe0a5d0a278350c11860ea30deb836341f060e8507828121419c60ac9048682c223cbf040104f8828b414460fff0772838840902094106a082d0439720bad04ce82e9408ca0b9d058a824d41f860995045a864ec1e0a0d0d0751837c42fb5131f86da824d23a3f0b93072983e4c12a60bcb0c0f4587e2ea20fa107298632c12a6181f8a498240a203f15c707e647fbe17261b6f072946fbe1d7a0bc506f2864bc32dd19ef823582f843ec11eef820087d14220a0e65095c473be145a0cbd05f6837b4082a12cf0cb746dbe1f26095305e583aac38dd196f8579827cc1f2609530255810ac38df19230701451be3c3217d68c37c2eb4394e165b022545ebe145a0a23075186d6c1f26044b0a1d82eb408461f890e3044abe145a04ab075583e4c12a60bcb04958392c3ed209028e97c788436120af08c97c28b41446099d053e8379429460ea28e17c28b4144611cf05d68292c1c960a5304a9838ac1d560ec30ea74473e145a0cbd06f687c14178512cf851182bcc1be60f9306a9812ac1e560ea305f182f0a3a9f126905e14553e145a0a230496832f41bda0965075182d0c1785144f82008380c17960f9305c98242c09020fc105aa4563e145a04150b3183f923d1f0bad053e83a8a351f1b7707d087c3c1f260933082a8743a3e1f0af305e586d6c2f4217d68e87c28b41446044b0efb8105413e60df304a98354c08560f2b070183f0c08460be3074e850ea3bef0401051685fe411820bad0468828cc1c66095307a9827cc14560fe504ce8380a36ef0a2d05118472c3196042304818380c1ac60ded0e53449de12560b2b07c98254c089604ab021586ede2b6e0e0289dbc2eb414fa0e028adbc28b414460d7d073e83a8c38c20bac895bc3c6c396f1c6b04c4452de1ad60e5b0d51442de12d60d1b057883bc41b621fa08e9bc70dc1d4515378c7582bc2326f0ec904c4444de1eca0afd076a458de08d609eb0c75448de378a0bcc8e1bc3af41205143787d583c6c2401103785a283d141bc917d78e538380a37af0e9309258240a3baf105b04a284b8c1276099105b585b1a35af0b070543811ac11d609eb04bd83a6c3781175785838121c150e046b06b5823ac13d6096b074d86baa34af046b052d86a8a38af0e2d0711811441da209eb07f5811ac16d60d5b04dd811ec160e0b87049d83dec280214968e4bc25ec08591497873187c5c138a14e68f8bc388c1cc6094d048283bf429ce0bcd0d6d8251414b210a90dd3863ec1e2a0f3906a4865623fcf1ca70fb383e4c1796092b02018108c117a0d83087345b9e1c46048d07718416c131114e784a683bf413a910e7867c87d6a3ecf09f105168288c1c4609330225812ac17560b0905d683a8c17f20de306a18244c1cc60e8d024682f32374f0e2d055483aa414ee04510768861cc1f3116a785f5847ac17c209d08e53c28b4144611270751812ac1d560f9304a9824ac1c96182b07e14449e145a0a23053e82f8c175a1e0707e14509e14460473025583a8c16fa0df904cc44f1e1ed20f4304894571e1ef61f4705b5836442d8f0feb076846b1e1cb6160706b583e44303918c7822585e243b0d1f4784bd83dec08d60b6b07f583b4413a20f910bee4791e16560953075983dcc29751c47881a8288a288f09d10bf6827ac08e20d91023582bac3c391d878516838b41bfa044b07a582eb437220a9d0232829741cd20e19058c834741dda043d067d811ac13f5190786f082f843fb91e078ac48112a2c0f0a5b072d811ac1ad60fab078d82fac3cd609888bfdc2c1c090e0a870235835ac11d609eb04b583a6c35f70ed10f358720239f70ef504fa8470a31f70451071185eec1da2044d04f583fac08d60b6b023d82c1c170e0f7b06ea850041cc60fcd04ba82414162517bb8711811441da209eb02358241c160e0b8704e1850041cc609050b75452ee13e20a2307ff811e41fe20a0904948664a3a770ff90b1d454ee08860cd88c9dc3e0c1569113b871682aa438c9163b8228823a414b2183906ad450ee145a0a230225812ac21b517db85c68244a37b70ba505c644f6e1f9a1cd1078d4576e145a0a2306b182e0c305604028d6dc388c160e0b8709cd4536e22a60e4d0d424436e31520bac8fadc123413c5175b8a78828ea36b71c9b051144d6e144608e305b1877e232b70a230239812ac2ad5165b8ffc8380a34b70e1d06ec4496e1c5a0e5b057d85d1230b70d9109224416e1c0a0b9104a284ccc1da1139b85898398a3b370f1b074d811ac11d6097b054384a6a35370b43075144a6e2f860e228e4dc2f2c1256090306b18108a3e370bcb048145c6e090e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef1143c82bc25cf3140105838121c150e046b06b5823ac1c36096b074d891e61de21c6b16dc4a1e647721d20983cc398c34ae0b069fdcc3ffc1c9d2fb99e0482cba6f730469052049ee61582125a9ddcc339478112bb986b5825ac31d523b985d888ae27b7312cd02254b6e6196209889adcc2c1c090e0a870235835ac11d60e1b04b583a6c1de20af1052083ec4457308b104c44f2e612220e11047e4d2e608020fa107f28105412aa08c106a84fce6080209f107ff82f441fa204310518838241d2e0a37049b83cdc156e0e01068082fc408122419076b837d414460fff1e6c850041b6e0b07024382a1c08d60d6b04758386c1d360af110ec8ab6428de2ed9049186d6c1f860f93093b8262c1f160f8d023a8846243b30ab909608295a5db30cc304618295c1ce20fd6956ccfb24144532d9846182d0c69e13cd985168be641c060bcb021583e4c12a60d7304c58112c09560b2b05d68c16468b2271905168288c14ea047506d2811741d1a0e1307e68558412720b7b07788295c1ad60abb0e9083b041429345985118a1641d45385986b5843c250b319df06db4c1664e3208c306db4fe6608d60cfa97ccc28b44b32090305e583e4c1316044b05d6826741d3a229892ccc28b47c3234991e4c82aac1d560a5304a98362c1c960bad04ce88a6614ea27189e4cc288c76320ea29a4cc28b414460a7d020982eb414960a5306c5811d44e33281907eb4ec661d7a0dd71c0c828b409160f9304c58112c175a099d053a8806242332fe907eb4f866145a0a23074e82f8c175a044b072583e4c12a6048b07558aba248333ce906db4e06665d20a22940cc113427b62fe8900cc3f5c3b362fe9822687b1414e20fb10f0d8262267d3044d080f48fa635ae15c7094d4b7a61446092b069582cac1f260a5304a9812ac1516042b0701829f455d30ea31974c3d8c1ac60cb49e74c288c6d92262914748d82428dd28e9851183a141e0a0db9055c826e414ae38690495834ac16560f2b093b83e4c14a6095306a98374c095609d30519810ac1da60e031120825f414fa0a61054883a8c22d60b509c34c288c46520d6306e18a2a41d460a7d0cb78380c17960fcb021583e4c14a6095306d982fcc1216098b07c58112c1e960bab054582b4c122624a907f286fbc14c20d1515c4492a61ffe04650ded4a2a6145a04ab055583e4c14a60bcb06c58380c133a0a75134448ca6145a0a2305e183a741a860e0305e583f2c1f260a53025582a2c7b91262985168288c175a044b05258392c1f260a5304a98122c1796092b06c583aac1c063809055c8295c6b920bc305f18f7261d460f63065a4d72614460d6306e183a8c0826047513444fb2669e2092316044db26145a090305e583f2c08560f9305298254c1b660bf304858262c1f16044b07a5812ac17560a8b0569827cc16560bad1c8483c141b720ab904dc8295c64923c4907b3829843e8a046507eb83bd42441324986f2811944d113c4985168288c1ffe0bc5068a8ae24133a0b9d023282e9417860b8d07c18466257130a2307ff8da241f060dc30751829d414fa0a5d048982da4171a0f1105aa4da26355626898ae283f5a75130a231c848d3c412462c090bfc8472449130a23049582cac1e56127707c98254c1aa608f304c5810ac1be60e0306f28104c17c6047504b24e426145a0a230496851bc12461bd71b04c358c1ec6042306958294c15160cb49e04c3a3c68112c098c37828b268130f471204c363c71e138098dad8729a50130401051682e4c08a60e5305a98622c1f260a5304a983d4c1c42092b067983aac1296154f05d64c7c6145a0a2305c98394c3fde0f9304a983a7414fa092b07558753a59e30ebd07514d3c6255e17ae9278c3aac1d4538f184a781004145a0a23046783a4c3cfe08bd15208b6c409560eab07c98254c15e6048b046582f2c12560e5307858392c1c062fb105d684abc17da0ded055c8379417860e21098f82f8c090211cf06a086aaa5f630a2d0511824b4133a0e9d05e18358c37de09bc96d8c28b47c22092d1a58828b414463cb1074e829f41d460d6305e1824ac1f260b9316584f2c63fde2cb18ba882b9a69632f311da88b74414ee04510768852dc17d52f318200827c4145a0a23075c851bc36b61e9909ad8248c1ac60f9309c98492c084609330739835cc1c060d2b0795826741b3a0e9d05298354c1366097306f9837941e82048106d48108436d6153b05ac83cc41c720ef905844b74608020a2d05118ed4450a20cc3055c851bc36b61e9907e18248c1f260f2b0925839cc1ae60d530701835641be6099d06ce828e41bca042107a08120276a3097d070182f2c1f96042b07c98294c12a60bb302398332c16560a2d05118126478a20d6304de8656c08ba1bee9e28c28b41786042307ce83c141d31285185118ae4414fa0ea304b183d3c1a9e1c5702474ae4632de1fef070182f2c1f960f93052982c2c1e960a8b07168388c65222091069e83f3c3a7609ae9948c10041dca0e21023281204126a0d41045a828346cc1209182008288c1bca0f4102408288414ba0d43046183a8c126a0d6307b183d3c196a1cfb059884f0a7c23040105168b78432de1fef070182f2c1f96042b07c98294c12a60b0b022582a2c16560bad05f6837b41bca0bc3071084c7c09020d41055a4b786080209f105168288c1ffe047d1d3082894197a0abd06f683a8c259e0be3050982df41bca0bc30710824ac1a560b2b07c98294c12a60b93054582e2c1ee617510240835041d6a0a0d068682e241f120b85055c82b9c374e36618e7d899862b8e042c9d30c1004145a0a2305d68112c14960e4b04a583e4c14a6095307a982bcc0816048b0465824ac19660a7306798342c1b1609cb059983ecc1fe60b530ba88e4841dca0e210240825041a822d2107518729c2c0a09bd06be82f8c08260ab9058a8259417860e95059a811d413620ae70e9786e9c39f52d2185118358c1ec60eb49c90c100413e20a2306f2837141e820bc502408345417820fc10210828847382) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe211ee68390416822cad077a890b408a20bcf15968ff32795b10c505d64b2b6139a097b05bd811ac1ad60fab023d8346c14821089056a49cb6491a0a8517c64acb6157215c29996cf024481a0a85077a8be3408020a2d05e2837941c423dcd05a08d0b4089e046505d68112c1f26092b1616c6dcc2385342d855e84de2485b1505056a4e0b666ea0e2c9416c25741171302d85f583f8413a13fcd872c89f34157a252493e6c288c37ae0923107c8290c388d3dcd8200829843026048092e6ccb34130a0a8510e64c736308a09ea90e6c2f14082a2f8d04674db3616f63f749366c388c14f20e7904a24cb3608020a2d134688d34324604ab075583e4c12a60af30725810541fca0fc502128ad36175a0e65024048d36491a258c9ea6c100412b2268d0ba889934491a378d020a83f94084a364d8690812024c9b0d850c91812ac13560f9307a9810cc15e60f33046883f9415c20ce109e84fe364b1a2f8d9e86828b26f1b398d082a824cc16660f9304a982bcc17960e4b19fc49636178a04149cc6c9bd41ea1298d9a02832f43a3d218d8200810541fca09250b1149a363a3e0ebd05118394c740a1fef04a9829f449e1248d85168288c15e609f30cb783e4c12a6044b0255810ac561b0903055e83af43d1d3d0d8579827cc1be60f9304a98354c089604ab021583cac1f862c0d05168288c1d3a0d43167883ff2581b33b505d64d036174a0bac9206cb6146429380d96c28a852501b140105838121c08d60d6b065d89fd624b631f507164afd61c5a28f50a0082c1c090e046b06b5832ec24b631f599ea83f74093a0914977ac3af46cea0ea2937ac10cc14660e330ed183e4c12a60f530225827cc14562d80947acb614658930f58bfd8500241eb2b5507e64fdd61f9a094d06a68b5d413113b7585608290256eb3e95058c4cdd619d20ae9134a4f5d639260be696bac5c6c1c45357586fe8396c1bf61c2294bacb414280131758499889d41f260abd0f8d4d9d61c661e1307a9829f414560e02913ac28b412660b3307c98254c17960e4b09db4c1d6536a0e5904ac8115c1ece2bb51ddacb61479292bb58bab85002676b0a2d051183f0c08460ded0a1d82f8c1ff929b58516838b44a6a0f130a008fce41b6e0b0702438b414125a09ed0235835ac1fae0e1b052d825ac15f621d9077883bb469e232d90bfc86a841f860b19124482f741dad2535989a836dc1d263f38989ac27b44daa2c3506b58cf541dae32350749836da646b3c351d44836da786b21d906db4b0d615360b7b0243864c41f9a0a0d15aa8375c157a0d25045a8122c21460a8a99eac38b412d60e5b055d82bec1dda163305ee8385416ca0cdd0520827041a3126d599aa83b5c1b6e0e931c6a835ac157621d9112a8a95271ab0a9b05bd8121c32620fcd15aa8375c146a142107b34ad56472a0e2299aac10d41c6a0dd707b38d5565b0a2f2492aac2d9414813955851183ffc14ea0fb507f183e325cab08c30232829d24cab0e4906e48262254ab0a4312ca8108a44ab0e2d06e2834942c660dd707768a1561c460cfb057d811ac1ad6097b054d8121c32620fcd11cac3c34161a153104c44d6562c6e0f1a92cac762421893995851683f0c084608c30cb44fa561c5a09e9077489a566f720eec9d4ac43c41ad6096b068d8f452792b32c5150a843c41ad6096b068d83bc415e23d1507c2827244a2a0989071a828d424120cde9e8acbbe4128a16b30bad494561f0a09c904c483c6c2412046b04f5863ac4c2b0417021a8285a542b08cf190ac3a4c5dc922158200828b414460b4507a282ebc1f3e091f06f2865bc15e609f306f983e4c12a60d530255810ac1e561d1a9af2c3abc36e60abe9cf2c25642b2211cb07018d2e411f92ee58200828b414460b971532826b41b5a0b0307818120c0946046707ef8c4141786092b069583cac1f260a5306a982e4c15160df313328125c5e4a0b3f05e282ad41bca04150710835040901266584ac8a5e423952a6593e283edc6f4a09591a324b19616861c049a32c43c41ad6096b068d83bc415e231790b1b82b9a6f4b040105168288c724a281918428d294168a0f4507cf8247c093e0de50d9582bcc1be6090307c98354c09560f2b021183f0c1ac61a9a9a52cb214564a1d9b0878826241ad613091ebc4bc9621e21d2f09e186a2457712b259a048377c19be1b2b14fc8240c4a4b0ebd107c4e4961d8e0baf0777839bc7c0a3c2508788536c1ad60d1b07788db1415e13c2596428582c13ce10f10e9784f0c1ad6096b068d863ac2072317893e2c2a1415720fb71ee28d714145d3dc592e2824bc6b8b385909604971670b2096b068d83bc415e228f918428db1614e21f409362c3f5c460a32d907e14cb1621e20d6b04b58346c1e760abb057d8341c1de20af113a28e51477093745847a86caa4e8b0eb1085b8290413120aa1078d8285408d609b50e4b4e51650321d9b04c4885e41b9209c906d885acc1f9a0a4104bd835ec19820ec10f44811ac1cd61533050a8270c17760f950da483d5435b53b8593dc838b414820aa11d824f6162ea218a296c2c388c400a0a4906a4833e41de20e1b068d811ac1ad60b0705bd8398c1ffe0e4f04a683732590b0ef7056f82dbc137e0fd71ddc4c2165e0a0bbf057a82b7a5e0b270507ba828fa4e0b0cf50e194ec161c2a0a15048e82692460b0db7047a83f5a5a0b0b071adc811ac14e22905870d82bc2620b0dff057a83f7a7c0b0a1f057a839ba6c0b0eff057a8377a740b189305164a816331209029902c28b4155a0ddf083582c5a680b0a23072987fbc12a60d7d12784801619620ef1068d835ac1c7609451fbc8fee267f32d81048148fe6145a0a230225812ac17561f1905d64a7e678120adf066f86cac25e12ef98e5b8388c1e360e9b0235823ac12f60a8707e6810b4129a1a709c7cc3f74388928f9855c84b045f7120f98a378ab627ef30e23070d8346c2ac2046b06b58344c160e1b1a9ebcc346c38d52d798701865bc3fde18cb14bcc5d4427c5317987d584ada42f3) (ReplayFast.packedGroup 6 0xf0d0731826241a0a1b99085486ecc1ee20eed06f087eb253670f0d1e4182d224367040104f88c2cc1a120a01048083bd41ace0b2707498ce4c1e560d5307698286414c130b39fa186b0c1c5a0e2313e98934c1eda08ed049e834f4167a04630531822dc1f5a096d04fa83bd44c060d3f1b19ca40c13d60deb05f5811ac1cd60d6b07d5822ec08f60b3b1aba8b60c15020d91075083a9458a527d38200827c4145a0bd107e8828c408120db7077a83f5c7c0633930495834ac1f260a5304c583e2c08960a8b172a8e554175a0ee508624934e1c5a335305548365c1aee0df7073682db44c060af715a9c65e46ae9335387a78f14a46a70a2d06fe82eb411860a5d023e86e44085e045106748641c11ca0a4106ea827041e9a225385de8295278a70d8f18294b14e1da2242d14c1827ac1a9a19ee9829cae4c16ae260306b78de4e4d9a0a3b1049824ea57270f9712c94ce4e1446042307e18e6541f062c6492c9cea4c119d3993871182f34129a0d4d07318262417c23c8319414ea4e792632929549cff8c562532939ec1824fc7a253c939e898b24e1c460bf507fa82f345127097b07bd8824e08d60b6b07d583fac4e270ed10c2d8274256270a2d05a987a642fc53d13872a8571c358e17fb19b1827b454262e131ec18cff25c270a43021187dcc086a0f8e9509c38b4520609eb06f5811ac1cd60f1b067d8266c130e39e307764ff8e145a0b9305a983e4c1ea60bcb04958252c1f8604230aed837b42fd139e385128290c0846092b069583e4c14a604ab05a58632414460e2304d4872e4117a0cbd07518378c1cc60b0d05e68353413120be108738276438d9336384fa83bd464c63cc304958f98c1f261f73021a8908c1c7d3e63849583e4c1726139319fe810d4633932639481827ac1bd6046b073583eac1e360d9b045d811ec170e099b05dd8a50c64463da307c9824ac79853da38200828b414460b9306d98262c1f16044b07a5812ac27260bad1851883e4394e0ea31711827941a8609f9052e8288416d130a385118388c1ffe092304b18398c129a0bcd07868950c13120dcf07a483414085208c3023283e3413620e749711c288c1c461ca707518b08c47f132238fc98f30c247238229611c3a341bc612369211c631c1459382385168f30c12560b2b0fb983e4c12a60db305d9811cc089604ab05d583dcc08560bad0dc88100c7d860af908e14fb0e13e218b90a0283a642d8a08c904b48e10c17093cc385168288c1f86042307c18570c19860f430b254fd0e733a0a1f077a83e4c1d260b6f02258791c73293d438516824b42ff2142892a1c388c1e9a330294a1c3e441b22210304c4829041e1a3c8305a483b0436d20bcc9121c3b4413a20de105f0850da488704951f814e10e13e20a2d051182ff411c6049904cc83a8c32d60cc9048983e741ed13d83821a8f6725b070a410472841cc1e9a0cd494c1c2b4413d60deb0235839ac08f60bbb056a83d34172932838914836f414a93c8387868292438d934838a008c73415a13883875282c7408a9308385f085ac241070d9104ea4fc0e086a355c9781c10b43b362abc9381c3b4413a20e9109b44cc0e1e1a0b0d04c48398c1c0a10a90b6486e62520709d107688840e1b2219069f01c2f5464fa0bd5093b4980e092a043507a38f67264073b7d07164880e14460ea306fc82df4080609f1051681264137a14270cad85b14125a18e9066484f1a67fb0e2d04e78114438ae0ed104b1827ac1bd6046b073583eac1e3609bb023d833ec130e16e7078a82f341a9a098906c487f9c19f209ed0eeb83bb41ff2113709698290276fb0aa90d184adf61d361d9b047582a1c28012d7d878d891e26afb04510e39495f6145a0a23049582cac1f2609530225812ac08562b0d07014a9f62eae048e993ec108c1f060a43107c4b1f61a520af09a3ec112c095615b69c3ec35ac16f60487103ec500425353fbd93de83c7a5f7b280d136e4def6090e2dbc93dec285419760abb0235835ac160e2dbd8a008c8f26b7b0e2306bb837dc1a1e307898dec27f41ba921bd919e8a034647a285506b582aec52792abd8c7083f32657b047b053d811ac1cd6097b078384a6a717b040104f88392c1296095307a982ccc16a60b0909b081202667b0df5051f48cf612d61a8506b582a6c090e2b550c984a4f61c5a38f90716824541c2a0b2507928e8f64aaa0eec951ece0f4163d323d854d82dec090e20f50c984d0f651ea240c921ec6cac1205383d9b6e82dd41bea0a23048f83bd41ebe049f07498377459ba221506f282bcc32de0f9309678262c09560dc307518104c176936dd996e89b7641ba3add86b582aec4fe932dd87af8247c1bba380c966ec38341f0628dd0c1683cd251bb0ebd070682a5241bb0b7b0a228bd765aea10f09baec100413e20f5104688338415c212929eaec35ac5abb0a9b1b664d576131e0fb707ff8f674126e0cef1e2e83f14082a0af307c9812ac3246272d047f4f1761ffe285d04c282a147f1a08fe942ecdc74095619231246810541fca04250200828b41726044b15a64f67614320a8f18ce4d6761dea15c292cec748c2801399d855982dcc2975319d8200827c457da0dd105e883f4414620947074b8255c11ae0a37079b82adc1c020d0105b8834a44c3a09591d8e4dc761f260af312c64ec76145a3075077a836dc1fae0bc5074989cb41bca0465170e82eb44c523db8970ec2af4540a10c4930ec28b460ea0db7077a83a4c4e5a0fd705e2810541bca0a6102328234c19a60f9305298112c15163cac95f6cf5344b9a0e8f057382ca465da0e31049882a241302048904788246c1a360e6b06b583bac605932ed8d61834d476d93ced84fa8273412f60b7b07bd8a3b608d60d6b05b583eac1a360feb0a9b83bc276db0b7106c78233c4e5a08c7023b8ceb408020bc506f2838847b9a0e4107a78353c665a140105838121c150e046b06b5823ac13d60e1b04b583a6c148209d1076883a441e4209890224823c2675b0401071182fd41fea040d05e2837941b4a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20c69f33c890439de0bac9b33c10cc15e62da69d33c1004145a0933069982ccc1e660f9305298254c1ea60af305e5833cc1c9609ab07f28a09c3bc60e0304ce8348412c92da7820a8b49c1fc925a787d5850cc350a046b06e48a4127d4f0e930d474ba9e5aba0d6b04b58346c1cb60abb1c5383f9c19ce2bf5105389852714f0e351a2386a8c776920a795be891e27e4f090f06af8125c7a4e0a35071a82cfc437a0fde9e93cd0f41bfd2d278200823445a8e0f509c93c10041fa60a33059982b2c1b96042b07a8856446eba09bd05018f2e411fa04811ec28c51a704f0d01183a4a09e5c560a2c9813c2e4c16a60f9307a982bcc1796094b19fc4af1e1446268d1f6383e4c08660bcb1bae8240c1e663175075e873a27d8f093302558e91a6d8f0b530ff78a63441552ac7882a824cc16660f3307c98254c1ea60bcb0725826ac376d20c79a3e8380a7e8f3add17a3c38ec16f6193107e68388c5eba10f1068984c6a5a8f08c11b264d51e20aa375c92a3c28d4528d39479eae82aea528f0e9310fd4c51e13e20b09047084d8412a20fd505484e91e1446375d177a8768a448f0fd50788859241ea13447871682b141d8a0a15068f4c11e1ca23c871bc3852dc2841378787168b3ec158a0ec519c3c508c1a3d2387848a83854730e09c1024e8e8f2730f2187048c83a841481218787168ca1c122a0e15048c8129419ba0eec9943ce3e41c5922879d6e85082790f0a2d051183ffc19ca29fb068182c0c090604670733832dc1d6e090f07f78357c14fe0aff05bf82ca44a0f2e071f0383bd413ea2b2d06ff4f81e5cf23bb49703cc3d41bfe0e930211824ac1a560f2b07c98294c1aa60b930545837cc776a0ef504df8afec77f6379b059f4efee086a258c95fdc100465e60b3f021a82f14156a0de506a086d8a53f7094f157d8fee243f7257d193e4fbee12d60e5b057d89bee1632382d078c4abee165232fb91bd83d1c7b060f8e967dcb6143a5e13c30a108ea541ad609c904b58d6541311377b85f582a6c35f53b7b87fc8788a56f70e471ec182f5a46f70e2d024a8ee6c57760f810220838c412620d31045b826dc176e0ab9072b823c41c36091b058d811ac1cd60b6b06ed833ec1db6095b1bdd85b4c1dd937bb871683ea422aa0f1895ddc388c46760e89053c839e412f20bc706bb829bc1bde041f070f82ae41c5e22bb0e7d89c4c3d6212c0915dc38b41f560a6b07b5811ac1cd608eb052d82b6c17b60efb199d83bb413d2282d058c4ccee44d60e2c919dc38b41c463c3b07b6823b4127a0d3d059e83cf408c60fa707d6825b413fe0ab915ed8111467553c3b87168388c47b60ced057682e8c12ce09a306d182ffc1572251b19ed8af6e39f62cca99edc1114543523db996d8363c53b6279b04b083584690529db871182fd41fea0aa706fb825fc15723ced1ace8795265b734db0553837dc133e2c929a6dcf16c1702096106b083d841d020d810568827ac1bd60feb0235839ac16d608bb023d82c1c16760bbb07bd84a6c1c460ef504fa8a62c161a0f4d07318f66c11ca242c9e2dc38b460b60ab906c78b62c39f63554982dc3c3c11be379a9fcdc3c841da12f9b93cd8de6e65e62cca93cdcb1ac28013b9b846383e5c6b35339b86788e1f41a353d9b84a6833f413a9359b9a4d839641b1e369b06bb837dc14ee14b70b534da6e149e0d4f144983d3c1d1e2a7d0a008cbcc5e05349b85278cc6c1772097707d7827bc17de342b16358500425360b711fa14cc6e6956044504c98364c1d1e361a928dc2c1c150e1d450235823ac13d60e9b13814d86e58d628eb10358a86e1c5a0e230d638a40c13d60deb05f5811ac1cd60d6b07d5811ec140e0bbb07fd8346c1bf63fab0716837f42802046d06b6810f46aea0f191b7583bc47c960af09b75c37f4159a0ccd1a75829041b220ce907508c6f269d70dfd06f08270444a528eb87168388c158a0ec504e2829bc1cbe0b5f05368398c160e0f070543811ac1cd608eb06dd82fec14f60e9b193583c34119a098907c882b5264d70dfd0ce1489ae1f521a5b078c4b1ae160e0a870235823ac13d60e9b08bc481ae1c1e35bc9fd5c24f41a7a0b3d079e83eb412da33ab94818d5f413d60beb0235835ac1f560f1b05cd822ec08f60d1b1aba88aac199a0ef510418b60a45570af110bc8b2ae094204189a55cdcac5e562d2b06bb829bc6f9520ab87a9839f437c52f2b85b8886ca6e572c2b070f8b4ac11be0bff0787827fc65e52d2b8716884ac1d8a09c5072f82d7c4c55212b96658383c5c952e2b87f2886346819262b98418adf4657a098907c88353415a92c2b8749880aa6857097b07bd811ac16d60feb1121480ae67960d7705378de4a6f9726cd051d838ec51da093a99e5c38b41c4626cb07b6823b4127a0d3d059e83eb412da2ccb04fa83bd46c6526cb9b258832c16be30830d448766c25012ccb93308a40c203e0f0d04f58353429e120cb9725838b41bfa1e2106b5825ac1a360e5b06fd88fa408da0d6d021e8b1f416320f1907788f92e09423b749725c343c6405364b99c58ee2c1e8e2443078f83cfc1bae0ef5045f838fc6726092b07c98571c358e17fb19fe8b84c48453b8b86a38910c15ed338b87168125473162d8b8554839b416da2b529cc5c28644315298b87168e20c1729218b8200828b41c5a0e2306fe8abcc19da0a67055b811b41ada09a304fa83bd417fe0dbf12048a40c358e2a9316168dd1413d60deb05f5824ac1a560f2b0235839ac1ad60f9305298354c1f5608bb023d82eec1ff60dfb1aba8374c1b660bb302398112c1e9604ab05d582d2c19960df3021e839a41e3209a913798119415ca0a6505d68120439720e41065e8290444060ce9021749bce17ca0a2511a94abce1b1e32f387168388c520615c70bfd827ac1bd60feb0235839ac16d60fab057583c6c0876047b067d82e1c19d6099b05dd8261c12762943103982f347326094d06a683bb41cc60989067c82f8453660f7104588511c128a0a410ef582c1240e70e2d071183d34161a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1351193749efe1ffe08ef12df833ba677f0fff051b896fc126d2dbf871a83d1c7d4d25bf85c7834a41c46293f05dc839e41af209c705e38255c16ae0d770537882fc16ea0ef51a8783dbc12b20e351d8f482fe15ea350f04ac838d42e92278f16bc82b3c1572047d0717823a417321fe507ad4a4fe707e0959148f83d3c5b3e3a9f1cef8d0fc587e3c3f16c78abea787f0447121f4b0fe1cc2243e9a1fc351c487f08c712474e0fe75be235f06e8838c412620e4706ab822dc136e3ddf071a8c47c11cd3ddf90ef8c77c19ea29df021b4e77e789e08e694efc1134254931df99cd8adea43bf0b75077a8847c086e3b1f04734eb7e1cc2094706e383e9c12ce2b5f1faf82dd41dea211f07938ec7c148d3f5f857a8847c148e222f055c8ad3a56bf0e35188f8291a46bf229f07a38e57c11ae0faf1acf4e57e151e040104f88d67c17a20a31074b83cdc573e279f1da78cbdc1dea0fd7182f82ae414ae299f1f0f4c17e4d8a27d3121e8f50c5bd22ad893cfc3944473e2afa95cfc38d4705e239f85ba8ca7a7b3f2ef71b7b4b67e15ea2c2e9acfcda7c15ea211f18cf4a67e4b3a202e98cfc79fc117a2a4115ab82b9a6d3f0e35194f8ea7e16ea211f05734ca7e523e348e914fc38b419da0aed053382adc17de209f071a8d47a413f251f05ba83bd4521e0dbf1d8fc75cc3d161ff316bc864ac315609029a8fc2bd4521d251f92278843c152d291f857a8b43a623f0af5157d4847e1ca22afa9f0fc2e3c145a0a2306ee8cfbc135a0b030781832dc165a04ad069182c8c092e301f988282f0c12560b2b08e583e4c12a60fa11c474cfbe08020a2d1c7782d141e8a08c5066283cb4547a049515378288c505e0ef304f98294c12a60a8b0665810ac1206135904de4e3be172e3a6f1c784c3be145a0ead15c78377a5edf0e5104a783edc145a0a2310b78377462de09ad05818120c196e310512834c5be131e2e6e90b7c3f7c123e2e6f85c78377455f63a6f85ba8d23a54df0b751dda4c9be139a0e4507664f1be1c5a306f056283b141a52384f050a4c1be1a522bf518ab8bebe13260d931ade49ebe1ffe0d45021383d5c19ae0f77023783a7c1b3e045f04af834a46d5e091f057a8dcba6d5f3aaf05ba8afd2755f38af07948351c1b2e0f7711178cbdc1bea0cf69c57c3d1c4e5e0d45066b8dcbc1bea344e9b97cf5d44429272f9d17838c41262099711178275c1bea0cf1070d8346c08d60d6b058382dec2802129b12a382f5a745f0fb71e1782e3c445f0e351f534f0be1bea32f69617cf21c1fcd342f821a8be6c163d382f9e4383d9a505f0401081b828b2405f0e2d04b58346c1cb60fdb057d84754539e26f7023883ba412ba18c9093c823c2539f0e2d04b58396c15f611d5137b83bb41dd21ac09567c37743da6274e9167cbd1c75ee0d6b068d8116c1cb60afb1f7d8b1f41de20b19137b8ee3a4e9f378f05c74ed3e15ea0ed695a7c358416c20dc705d38249c158e0a47071a8564c511e0cc706938edec1ab60b5b0235839ac12f60f07103e4f13e13ae0af5197d4d13e501a3bb49227cd63c087d384f865d82aec08d60d6b0583850045e8d378f94068fd1a4f1f0af51f534ee3e35422caa95c7c3bfc6c0a0e9306ee8c8125b1f2ef71dda4d63e1c460fff068182e8c19fe0f7f05ff83a4c1bba250f057a879fc117a2a411bb385d42591f0ddd07af4d23e1bba248f857a8cbda711f0b9310fb4a23e53ee1fa302258392c12960f9304a983d4c08660b3305a985d446a8d2d0f957d83c5a6a1f2afb06f34943e612e1751104b4a43e55f60a969887c2bd4790d210f91fb8c03c1de2240f07d5825ac08d60d6b04f582a6c1da22e7704e84903e31d609eb02358b5f2601f0e1b068d811ac1ad60beb0768827447f360ec90bee48fde15e20e1b068d811ac1ad60fab1bbd4a7de63ce268d0ba8487de166610551c934bbde52ea30849b7bccfa4610926f795ba83c6275ef096b12ce8969a65ef2d5707898500413260d93058383c1c090e0a870235839ac1ad608eb070d8296c19760f9b053d825ac15f60e9b1b3b8f9dc1c6a34470d51891e27cef34371beb4b9de089219369b3bc28b4144622b7058183c0c1e4604a3065b8243c1abe04ad0591837fc1786092b059583cac1f26095306a982e4c12660ecb0519810ac1be63eb7024b8f21c450e0fde9f5bce7941fbe3287077889bec16321aa1115548ade080209f1179b82f441fa20a31048483a5c11ae0b371c134bcde145a0a23109b828f41c7a0a0f052f83bfc1ffa042b04a982cac5a0a21791af2484de486e0e5904ac8d0dc586e323714fd82b9a646f0ecf067b85d5c082d2c378d518a032686f30370716490de1c5a27d71beb8c0de158a0ec507f38f21c670d37d79ade891e24faf33d704bb83ebc48f133d79fab8c79c1c5a29d7056283b14138a239694ebc6a8c57ea3b57137a8de34604e3a67082a8d99c5b4e0f9304f9865bc089604ab04a9810ac1206276704674fd5e1b1e2b571dab86a8c57e93b57867b891e256af17510b0f8c25c6ece08ce96abcc11c7e4e2ea710ab8eed462af14b717a34855e1c5a0ac507628271411ae0faf052f83f9c12b22497078f8caf43b3637bd1781835ac12f60d7b055d811ac1cd60b0705dd89a5c472f2d971fde8347a5b2f3b67137a8de34604e04111d3383b5420aa047d0cb78b69a4d2f34470ba88587c3fde08bd023e8365456aa0cd4924bcf5341a3e3947050a4c25e6d8e0a2c904bc905c4ace2ac70200828b4448e0f51048882c44717a221707c982f2c1c0615b7073e82aac13560bad052983d4c531a0bd307998a79a442f040105c98374c126629e6920bc100415260d850c918d014448e04ab0555826ac1f260a5307a9810cc17a60f3307a882444162229e798a38120263cf268d1e7383614324604ab04d583e4c1ea6043307998dd7279cf0a2315e38415412660f3318ba83e4c1ea60bcb04d5874da6ecf31f1140449d9e7cce0a2c9db3c3614324604ab075583e4c12a60e531b334959e08660e3307c983d4c1456) (ReplayFast.packedGroup 5 0x5421074f96302a84304012c1083c0416ee6740ac10c28b4bf8209ad06af9ff041fbe37ff06ff5ff0619ca5b80afe0c1004af820b0107e39ed02af830a2d39e082ab414be4bc11bff83bfa97835b8106ef5cf069b82046f05379b70412de0df528c05b7066ffe0e1ea6e0de70419ca2fff06a28b23c838179c1b7209470494820d291567828faa3834ac125208247a8383091f07af83a4ca9820ab90497834a4533e5ac117b782f9ab5830e3519f75ab06c98209d6a560c3ffc9e820e2d07ff9c3041eda0d7f3a609e30417bd74c186729ee02a9830e9325a0593066ffe0bb6a260df904f18337ff04ff56306133e76412460cdffc12fd70c1a0609d10419ca4a40a060c3ffc173e5f41b60083394b4814f4185bb82fdc081e6741b00096e0411ed7b4184678dffcb7025400a5a0c3ffca2820d45066b811bc1d3e0d9f022f8257ce2820b2924a083394d2820b751ecf5a506685e2214a4a0d6e04123d714193d782f9aa28337ff372097904fc83664105ef57906d4820b8eb720c3ffcdf020b9ebb20c39fcb8820edeb320c3ffcb482638106bf56906f8825e80b520cfee494835b81051382b5c16be4780a120c3ddc9c017c4186fa8fee2b8830fff071b94e041f7d7441b600951065ffe0edf2c20511061cde37ff050f561065ffe0ddf046783a4c4b7d5041bfc098106bf020df504935fe06bd025f819bff82d9adf030a27056b8397c16be0d1f23c0c37d4d9017b81a1c09ae02b7030df52f405ae06c7020edf12df828faa7030df52b4058e061bea4580a1c0c3a4c176e0b67199e9460493026d00aac0db00419ca7980a2c0c353cbd01798187ff835fc1efe6e80a4c0c11fc1cfe5680a8c0c3ffc15de0def020f95a02bd030f4f3740c231c7f720f972b40d0a041dbe4d0104bd82dec08d60d6b07d5833ec650e7100a140c3a3c1a522fbd05c75b2061ffe0a6f04cf82e7c1a523447065d82aec1d76046b06b582dac1e360b0705bd864c41636140107e68b1f44caa0ef0a380c3f9c16523386ad80c388c17ea0ff5048b82ca4ca0209cd04bd8fe64650d6d018749944029a030e2305fa83fd464dd65019937825ec16f6046b06b583eace2037e010716544061e2609ff05ff97002fc030e5b055d82bec470d4e0187ff82d1c1b2e0d7706fb83fdc1c1e0d0f07878dffc19ee0df517d7834a462ad5c0186949e002d8030fff04ef8dffc11fd5401820082c046ffe0e26bc00cc55c78de40012400c35141a3e37ff046f580066ffe0b0ea000ceed415ba22ce97ffc233c6fff0ce50749837741f6e0a2d05118f3fc16060f0307918128c08ce0cb70596812b41a460b23197f8125c620a3c86997fc25641c6a301e9e7fc83fc71fe0e511b028f21a71ff0b1704ac838d461dd20ff99df89efc66fe04a715bf895fc122d2b7f87288c43a66ff0fff12df83a9c4afe310f068b495fe12b20e350ac982bd41ffe2dbf055c8393c1c4625bf05fa83fd4154e0e3706fb8267c155e0bcf0474834a46f7e0ef51d8f832fa6f7f))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xfff30d08367cbe8161a184c783a3c1bea2fff06ef810fcf38176a187ff8117c15fe0d7f06fa951041bea09ff06ee82f7aa5430e2d365083db411da045f22605b2861ffe60a10553838dc1bee0e9f04cf83efc1cfe622104ac96c04b44160a1a12093c8408820cd7326097a029e430fff23908367c173e5580a390dd4848a42532104af82f9c12b24c20a990c38b4fa420ced26905f4869842095907f3934865ffe5e80ba90c3944165259212290c2e04084e5040ac90c38b4bc420d45056283b1414de0b5f17ff91c02bc437a212b10811bc12be5220ab10d18845ffe096ea310cbffcd4417a21867297a02b44348c1076f5a886087e041705949488661ea7800b110c3ffc154e0e3707df839fc9843) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x97705d783ebc19de09ef3fe091102b74352a1212083ffc8742042730208269a87430fff3ad08335c1a6e0df535605d686149e0fff2cd082e7c1bea4800acd0dda84169e) (ReplayFast.packedGroup 0 0x8020fff2fd083c041e524f40afd0c3ffcb742)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 86 ||| pos 88 ||| neg 90 ||| pos 92 ||| neg 96 ||| neg 103 ||| pos 104 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 86 ||| pos 88 ||| neg 90 ||| pos 92 ||| neg 96 ||| neg 103 ||| pos 104 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 86 ||| pos 88 ||| neg 90 ||| pos 92 ||| neg 96 ||| neg 103 ||| pos 104 ||| pos 124)) (b22 : f 22 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b65 : f 65 = true) (b68 : f 68 = false) (b76 : f 76 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b86 : f 86 = false) (b88 : f 88 = false) (b90 : f 90 = true) (b92 : f 92 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 65, 85, 90, 113, 131, 136, 153, 155, 169, 172, 176, 181, 184, 193, 207, 208, 248] := by
    by_contra hno
    have : (pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 86 ||| pos 88 ||| neg 90 ||| pos 92 ||| neg 96 ||| neg 103 ||| pos 104 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 131 ||| 2 ^ 136 ||| 2 ^ 153 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 172 ||| 2 ^ 176 ||| 2 ^ 181 ||| 2 ^ 184 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 248).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h172 : (2 ^ 172 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h176 : (2 ^ 176 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h65, h85, h90, h113, h131, h136, h153, h155, h169, h172, h176, h181, h184, h193, h207, h208, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R4.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L3Data.link m sz extraU0 extraU1)
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b22 b32 b42 b45 b56 b65 b68 b76 b77 b84 b86 b88 b90 b92 b96 b103 b104 b124


namespace Packed33Bank.L4Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 65 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 65) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 65)) (b65 : f 65 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [130] := by
    by_contra hno
    have : (pos 65).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 130).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 130/2=65 by decide, show 130%2=0 by decide] at ek; simp [b65] at ek

end Packed33Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L4Proof : Packed33Bank.R2.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L4Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L4Data.link m sz extraU0 extraU1)
  have b65 : CertH5.Sinz.extAssign p w 65 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (0, false, false) (by decide)).mp ⟨i, (coord (q i) 0 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b65


namespace Packed33Bank.L5Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 32 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 32) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 32)) (b32 : f 32 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [64] := by
    by_contra hno
    have : (pos 32).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 64).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 64/2=32 by decide, show 64%2=0 by decide] at ek; simp [b32] at ek

end Packed33Bank.L5Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L5Proof : Packed33Bank.R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L5Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L5Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L5Data.block (CertH5.Sinz.extAssign p w) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof (Packed33Bank.R1.main (Packed33Bank.R2.main (Packed33Bank.R3.main Packed33Bank.L1Proof (Packed33Bank.R4.main Packed33Bank.L2Proof Packed33Bank.L3Proof)) Packed33Bank.L4Proof) Packed33Bank.L5Proof))

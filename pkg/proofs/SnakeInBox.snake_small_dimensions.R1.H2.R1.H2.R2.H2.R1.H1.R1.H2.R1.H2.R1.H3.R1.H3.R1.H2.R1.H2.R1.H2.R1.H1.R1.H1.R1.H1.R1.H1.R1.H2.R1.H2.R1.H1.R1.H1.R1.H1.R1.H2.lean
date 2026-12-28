import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(37,true,true),(1,true,false),(60,true,true),(0,true,true),(45,false,true),(54,true,false),(44,true,false),(38,true,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(37,true,false),(1,true,false),(60,true,true),(0,true,true),(45,false,true),(54,true,false),(44,true,false),(38,true,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235)))) (.fork (.fork (leaf 1275158531) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))))) (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 84122371432583) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657)))) (.fork (.fork (leaf 118482109776547054372307076) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188135269272494218) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25840603750407) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (leaf 96217938911367) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177397289094))))) (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 97316511015053))) (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114910844559503)))))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 114910844559497)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 14698111115))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236565))))) (.fork (.fork (.fork (leaf 51129505521691) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))))) (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 1302559) (leaf 18144022454287)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 52228882915351))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 30239724199943)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33538124898317) (leaf 59927477723179)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743847) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 105015105904783) (.fork (leaf 131403384971407) (leaf 131403384938639)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 64324987412517))) (.fork (leaf 64324987412501) (.fork (leaf 64325255864341) (leaf 64325524299797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460773) (leaf 134702859460757))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 1499191)) (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 30239992635415)))) (.fork (.fork (leaf 65424633258007) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 105015642841239) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 67624059232283)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377182341) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 57729259986953) (.fork (leaf 57730333745221) (leaf 57730333810761)))) (.fork (.fork (leaf 57730333745161) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 128107132035271)) (.fork (leaf 128107132035209) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 1679437) (leaf 51132458688581))))) (.fork (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59928551710733) (.fork (leaf 51132727140421) (leaf 51132458639373)))) (.fork (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 121509793800333)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 62127843434573))) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 123709085556937) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 140244250521373594172883144) (.fork (leaf 140244250453817950360633488) (leaf 102158438020455122562727954))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 46734814781461)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 134705007206611))) (.fork (leaf 121510330785941) (.fork (leaf 121510330671253) (leaf 134705007206549))))) (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 1761367)) (.fork (leaf 52232775720983) (.fork (leaf 65426915254343) (leaf 65426781003799)))) (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122609976631495) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (leaf 103972048137830297584173128) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080)))))) (.fork (.fork (.fork (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 119311441666201))) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 138003542139035) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639))) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007394360208863641758)))) (.fork (.fork (leaf 123710025212113) (.fork (leaf 141302345474265) (leaf 141302345474257))) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216701431968) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 65427989127267) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 66528037642313) (leaf 108807751456828358694338600))) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147498100659037338362216616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 67627280851043)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385)))) (.fork (.fork (leaf 62129722695729) (.fork (leaf 70926084153425) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528440393817) (.fork (leaf 66528440393785) (leaf 66528440295513)))) (.fork (.fork (leaf 66528306077785) (.fork (leaf 66528305946681) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8523833451))) (.fork (leaf 8255332459) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))))) (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 2089087)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4342047) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4325687))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4342095)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4260199) (.fork (leaf 4276583) (leaf 4309351)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4358527) (.fork (leaf 4407683) (leaf 4432411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4505997)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4424145) (leaf 4489681))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4473303))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))))) (.fork (.fork (.fork (leaf 4522461) (leaf 4538845)) (.fork (leaf 4456927) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4440549) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4506093) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 4522495) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627))) (.fork (leaf 1531915) (.fork (leaf 1532043) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 14227767307) (leaf 14362001419)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1925259))))) (.fork (.fork (.fork (leaf 942091) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 9663832080)))) (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 92368640737296))) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))) (.fork (.fork (.fork (leaf 16308633616) (leaf 136349106503696)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 12080021523)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362001427)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 10201030680)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 116558433779736))) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))))) (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 14698217512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 116559775957036)) (.fork (leaf 117659287601196) (.fork (leaf 11543601196) (leaf 136350985551916)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))))) (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 117659824472116) (leaf 12080537652)) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 109963377180726)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 136351656640566) (leaf 548923))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14362001467) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536))))) (.fork (.fork (.fork (leaf 876603) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14227767363)))))) (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 876611)))) (.fork (.fork (leaf 1597547) (.fork (leaf 942147) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 117661971955796) (leaf 123159530176596))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 14228021332) (.fork (leaf 136353669906516) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 14362239062) (leaf 136353804124246))) (.fork (leaf 15034179680) (.fork (leaf 1925339) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 136354475212896)))) (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 97) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 108312969388163) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 81000833945388945089052676))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 122109330011298504530632850) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 119309428007063)) (.fork (leaf 3959660571) (.fork (leaf 12550627475) (leaf 34636696870927)))) (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 124805644050563) (leaf 59926403915789))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 130304812884133) (leaf 131781917195880447467618452)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 127008023044231) (leaf 99135754527523827993837576))) (.fork (leaf 128106595147973) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274))))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 100949364644899552838074382)) (.fork (leaf 114912724066449) (.fork (leaf 64327135043605) (leaf 135804653068487)))) (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828))) (.fork (leaf 105181121531399715726917660) (.fork (leaf 7181459523) (leaf 15772442787)))))) (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 57731273482311)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 148707174052606756504830124) (leaf 62129722695761))) (.fork (leaf 62129722499121) (.fork (leaf 8255332411) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 68727732019293) (.fork (leaf 139105067180221) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4227361) (leaf 4292897))) (.fork (leaf 4276533) (.fork (leaf 4260159) (leaf 4227397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211019)) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4292957) (.fork (leaf 4276585) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4473225) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 483339) (leaf 13690830859)))) (.fork (.fork (leaf 112159850332176) (.fork (leaf 9664618512) (leaf 483347))) (.fork (leaf 13691412556) (.fork (leaf 15033589856) (leaf 1925267)))))) (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 94568200896536)) (.fork (leaf 12550602776) (.fork (leaf 112160387203096) (leaf 13691543628)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 112161460944936) (leaf 13087637548))) (.fork (leaf 112161729380396) (.fork (leaf 112161863598126) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 112162400469046) (.fork (leaf 13690830907) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 1925315) (leaf 112163608428616)))) (.fork (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 13691084876))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 50 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1eb80eba1b5d05ae01ae875760d5c055d04ae805707977072e032e8697414b804bb0e2e062e8117410b800bbc3f381f3a079d0dce05cec07383b3a0d9d02ce04cee019c1e9d074e81a706a760a9c029d0e4e832701277c1138013a1f1d078e038e86c760b1c031d0e8e834701477048e008e878741c380c3b0d0e050e808743838183bc0838103a001d0ff607f6c0fd837da0bed01f60ef6e0dec05ed04f6807b07bb60eec06ed0d7682bb00bb7e1cec0ced0276823b003b43edb07b603b686db416d806db875b035b40ada096c016d879b039b40cda1a6c0a6de026c1c6d0636811b021b6006c1fad07d681eb06eb705d601d6876b41b580b5b04d600d687ab41d580d5be1aac0aad0156872b032b604ac08ad005687cb03cb703960d9682cb406583a5b06960296824b402583c5bc1c580c5a1a2d05160116c3858185a042d04160016e1fcc0fcd03e686f302f3603cc1dcd06e6817302737f00e60f6683b340d98359a0acd80b307334199a04cc08cdc01983e9a0f4d03a60da6c1698069a1d4d06a602a6f04a600a6879341c980c9b0d260526809343898189b811302134009a1f8c0f8d81e306e34171a038c1d8df06c602c68263403183d1b0746034686a341518051b872303234091a088c008d87c303c340e1a1b0c0b0de030c1d0d0686814302436010c1e0d070681830683705060106870341818081b0406000687fd41fe80febf0dfa05fa80fd43be81bea05f5867d027d403ea1ef40ef5c0de835ea0af5017a0e7ac19e809ea08f5007a0fbaf07ba03ba86dd416e806eb0eba06ba815d412e802eb879d039d40cea1a740a75809d071d418ea04740875f003a0fda83ed40f68376b05da01da876d41b680b6b826d006d43d6a0eb406b586ad02ad4056a1cb40cb5e04b408b5005a87cd03cd607341b35059a80cd074d7069a029a824d402683c6b071a031a868d41468046bfc3868186a0435041a001a87f560fd407d50dea82f500f570eea06ea8175413a803ab0f6a076a81b5435a815abc05a839aa0cd5026a046ac01a83eaa0f5503aa0daae0b5403550eaa835501556095401550f2a839501957c34a814aa02550e2a062a81156085400550fca83e501e570dca05ca80e543b281b2b02ca04ca806543d281d2bc0d28352a0a95014a0e4ac1928092a0895004a0f8ae0f1407150d8a82c500c561d140d15028a824500457e1e140e15030a868502854042b0e0a060a810541028002b87f903f940fca1be40be580f9077941bca05e409e5e01e41ee5077281b906b960ae402e50e728339013970472007287d941ec80ecb0db205b280d943ac81acbe0564096500b287990399606641a650532809907197063202328219400c83f4b07d203d286e941748074bc3b481b4a05a504d200d2c3d481d4a06a50d520552e02a41ca5065281290229600a41f25079281c906c97f05920192874941a480a4a09258049078941c4a06241a25c1448044a1c2506120212c1048004a1fc507e203e2f0de205e280f143b881b8b02e204e2807143d881d8b81b106b14158a02c41cc5833101314118a00c41f45f07a203a286d141688068b0ea206a2815141288028b8791039140c8a1a440a45809107114188a04440845e00441f8507c281e106e160b8403850ec283610161704c200c287a141d080d0b0d42054280a143908190bf02420442802143e081e0a070586c102c14060a1d040d05c0a08120a01050f020702c0c08340a0a0501020e02f060202028201400083ff307fc03fc86fe417f007f3877e037e40bf219f809f9807e07be41df206f81af9f057c017c873e419f009f3047c007c87de41ef00ef386de02de406f21d780d79815e025e402f21e780e79e06781a79053c809e071e60c780479043c801e07ee707dc03dc86ee4177007730edc06dc816e413700373fe1eb80eb9035c86ae02ae405730e5c065c812e41170017387ce03ce40e721b380b3980ce074e41a7205380939e01381e39071c818e068e60a3802390e1c830e010e7041c001c87f641fb00fb30dec05ec80f643bb01bb3e05d809d900ec87b603b640db30d6c056c80b6439b019b381360236401b21f580f5981d606d6416b203581d59e0d58055904ac8056079660e5806590d2c8296009670e2c062c8116410b000b30fcc07cc81e6437301733f01cc0ecc836640b301332019987a603a640d321a980a99c053039320c99024c044cc01303e320f19038c0d8cf058c018c874641a300a33048c008c878641c300c3386860286404321c180c1981060206400321fe80fe9f03f40df482fa407d03bd306f402f4827a403d03dd383ba01ba435d20ae802e9873a033a409d208e800e9e1f680f6903b486da02da603681d6906b4815a025a700b40f34839a40cd034d305340134871a418d008d3f821a001a43f520fa807a90dd4c175007521da906d402d4e09a801a90f5483aa01aa61aa80aa90154872a032a7812a022a401521f280f2981ca06ca4165203281d29c1a500a52092900940f14c1c500c521a2905140114f870a030a408520828002987f203f240f921bc80bc9c07903b920dc902e404e4c03903d920ec903640d64f0564016487324199009930464006487d241e900e9386d202d2406921d480d4981520252402921e480e49f819206924149202481c490624c0890109200490fc407c4e07881b8905c480e2076260d88058904c4806207a2783a201a2435120a880289872203224091208880089c3e101e1207090d840584c06103a120d0902840484f8042078241c1206081a0982820082438120c080409c101000121ff107f803f8c37e017e203f10ef806f8f02f804f8807c43de01de303780d7882bc405e039e3833c013c411e200f01f7183dc01dc436e20b700371fe1d700d7102b8825c005c43ce307380338869c414e004e3871c031c408e20870007187ec03ec40f621bb00bb1e03b01db106d8816c026c601b01eb1075881ac06ac705580158872c4196009630458005887cc41e600e63e1b300b310198874c034c6053009310098878c038c703180d18828c40460386306180218820c400603fa3c1fa00fa21bd105e801e8c3ba01ba205d104e800e8e1ed00ed1036886b402b4602d01cd10668813402347e00d01f5107a881d406d4416a301a80ea8835440aa012a38054079441ca206501a5182940094438a20c500451e085000510fc883e401e461b900b9101c887640364702c804c8806443d201d2303480d4882a4405203923e0c9004910448802407c460f1007110d8882c400c470e88068881444122002230f0807088184434201423c042038220c1102080408c00203fc20fe103f00df0e0be003e10ef083780178609e001e10f7083b801b87f0d70057080b8439c019c204e18238003843ec20f600761c36c016c203610eb006b0c0ac012c201610f300730f03300d308298404c038c3063002308218400c03f4383e801e8437420ba003a18768036840b4209a001a1f0f50075081a843540154301500e508328409401143802807c841e4207201b2182c800c843a420d200521e092001210f108388018861a200a21011087080308702100410800843f801f8303e00de082f0407803b83f06e002e08270403803d820ec181b006b04158202c01cc1c1980098208c100600fa0c1e800e821b4105a001a0f0ea006a081504128002830f2007208190434801483809007104188204400841801007e041f0207801b81f05c001c0876041b000b0304c000c087a041d000d0386a002a0405021c800c8181200220401021f000f01e07001b01058080c0074060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9b0539823cc1916088b11644fb2619120b0105e885f4417121e0f05878b422459336710f044f3261aba1ebd0b5e893263f2625d10f614a3261b5630c986b985c6c2d853f498bc985bf413360a73060d4ed262db61edb0bdd4cd2613b6168091a4c29c45a913d498ef185e4a5a9316710ef14d5261aba1ed5056087f742c1221498af58f92614e60d0a9724c7d041bb1364984528230c1a361f1b053985dcc19160cab1b3882792489309d306e28a1263f261e9904cd8fe2614e60d4a97c4c29242e2a2b6104bd4ee263c461f5295c4c21c43f113389852485a0416f62d898aed8276a6b130c8905458292c3f121e310ef4486266c0217149f44c32243e4a08650fc485d2417a52a8986ae85e4c3f260cfd0f3182f64159616cb0539879cc40120c5b1fd84bc2618e609730539835cc13362009052d8a1c27a130a7306394b4267ae20a089a84cd9c42c1125098fa98798c1265290990848230a62130a73042d484261a36171b0539835cc10b60b9b0fa98798c2f252209851485f6278130c731604c29cc401134099004829cc1916367114588582240130d1b04614ffc63ce60c5a97f8c229447e137f18fec8358c3e313bf19c588357257e30923069187cc247e30d5d0bec82b2c2d960a730f398346c13361deb1a584fbc63f260abd0fee4dbc61aba0abd051188bc43ea532f184b1824ca45e308a504618b3c62fb20d1b053982b2a71e30d0d0b614a3c61aba0c8b0b45829cc1ae60d1b04cd82fac69612b718fc48cdc63f621f0091b8c29643d313d7197d88b5c61a16170b0445829cc1ae608f3042d85c6c3f3638709b38c3224175209a90fc44a9c61916098b0539823cc1a36099b0f2d8e1c6118628718bc987e4c3cc63fb18b6987d4a5f630d5d068588f441aba088b1458823cc157a1f9b0fc94d6c619120b490ba482794114a1f5305118ff825d6317210f804dac61aba0c730fb9829cc11e60d1b04cd87fac69631f930fee8e2c6157a08c29458c5c2c1ae6171b04614fcc614461f529798c35cc17d5373184f285c2c1ae608aa9598cf0c4115d3331869087c0246631f0b0bb982eaa5a630b3f0feb82ffc105e1edf0aff8223c177e1fb714188207a4c631fdd049187e4a5463162305e94c8c610321fe90f124f0c61a061fae9618c229413c93431865c858da48631f39065c824da5063088d1818ce7046782202117e8c2fcc18160a7304798216c11363e2091e8c7f747ba30a730af54b746114a1f529ae8c230c4ba33e1105cd4e74616c61fdc94e8c588c3f2531d18591834c412993ed184a68bb4675a20d9a9b68c29cc133526d18539830aa75a31e7305b54ab46163a2fe09968c5c7479a122d18fe087c2279a308010544887842d723b510b50836842d0209db19c88576c16f60a489da8c2a245ca228c104ae87c242d4e0da7056d82f6c12f61ebb052482ca415a12e51840082a2440a20a4904bd835ec15b61edb065d821ec3e760ad10f8487f04172120518544832a43e520ad10f8485aec572315db053d4ce463ca60cdb04ed82b6c2bb616a70b0b88d8253230b5d04fe87bf419653e9191c0822242f721ef905d84ea461002095d0b538369c15b60bdb047d87aec2d52289186e087b4261231e5304bd87dec15b61fdb0b2385a9c3c2e171504ae82c7451c12d11858e8c3826a2308730fd749446136a39118b8d835cc1b5531118fee8844617061ec29f08c35cc2e352e119120829226c230a890f2982dec128e09a70b0b8292412ba0aa90fce8e0462e2a0c3306694c0462bb6201184a385c527fc30d8305e94bf8615121e53065d87aec15b60bdb04bd8305c1b4e0a49066987e7412b929e18f4c85f6263c30ba506694878615121e5319b082574163a30e10524825ec3ef60adb0fed8591c3c2e17151470c22cc19a530e185448794c3f3a0aa9066985c54182e2b61856d8591a66c33561054448d8612ba0b1d16b0c7e7419a535618b538369c174e0adb05ed87f6c12f61ebb05a3829242da208a90b8a4c98616ba1fa70bf382cf468c30c5304fe8594a70c30c890f8087e2411820da90b284be861b8a0bd29bd0c5e543be927a186448318414c20c5099d0cb50460421ec29ed0cb5043ea52da185b087e226b431e730b658376273430beb06b98296a63430a890f29825ec11f60c17171049a8615b616a69d50c357418e634a119e048a861aba0c8b1ce08d28614e60a8311404e28616ba17bd053e8594a414308a506ec4fc865a8216c31a108799418b6165b0f3985dcc2d961f4b19204d486155616ab0539879cc1a360c5b1f10cb50468412e2185248334c4c4308f11d10c5e942d512a219a008322264430b210f8048886198617d9062187a6268430d5d066185b0c150630218f5987d4a40430c890f808284416421651126085ea43f1133c18639825cc7b830a7306b98346c14b636c09ce0c322c13160a7304798346c3cb636c196a087d4c3d6616c29560c32241a5e1f889160c2a2418d2166905244d30612f60a489260c36a43c2216509460c21ec14f60adb0aed8305c134e27419b008257276830ba3059e4ad0619120b890fa948d063d660d830f614b5062d6616c29aa0c79cc18d525418f848222415e231418f5885a0242830d1b0539821aa5c830a730fb54d9062daa0bcd04a0826d254831e73058d4c9063d320dd89120c2b6c12f53c418fee8b1063e021feb1220c23cc3ee5384185398266c2f253041856d8576c19b60a7b0b4082bc43e113b8185c187f72570316171b008e6024703080104ed829ec2d020cf10f844e6062d760b7b04d38860613a21ed105448257419520bc905244aa0614e617aa9940c2b6c19b52281868d8330a79031ec504c2827926903080104ed829ec3e12088906788fc062d6216809780c7ce413b13701845287f624e03084306e28256256030a49054885a0246030a890f2982dec128e16171b0085c541b4a0ba51f00c29245c031f1d06694d80660021e529300c200413b60c870f4385a042f7216b10b7c4d0063e021f8904b9835cc2d15300185d987ecc19a5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2295866d8276c4e520adb0aed8779c2c2e3384984ac5ae43d72086e9f8ac28dc2d72168e9b8ac29c410e21f011510831cc17522ee49e8ac31cc12e60a7306b98342c2d163508988ac272c185609b905024b85614920b9d1700498565aca16369d0ac36dc2d7217ee990ac77ac2fd61feb0f3985dcc11e60a2b05e587dcc3e0209b90538828126fcb0d5d0497879dc3c9e0baf04d785cbc195e0aaf06c287f7453cb2f6505d4887962bd62f651772c29cc126222049372c2d7413da095d19c288b962e061f03059e4b3962f460b3c9a72c77b42d6208889c72c31cc7a0a1f009872c3434115d20e58b04831c47e892f658644857ac17d60a7306b98342c2d1624649eb2c7fac3fb92d658b5c858ba6acb15eb05f5829cc1ae60d1b052d8b504567233a09b32c357415060ac29d32c5c542c8e0d47056d82f6c6d0a1ebb04e8491963f12367106388582260cb1e2905e648196136a36a50b6a8b1026f4b0c0b04798226c2d852ba585088a882674b0c89115087e2449820bf306058d49414e608f304218216c11363da09b52c35741b6a09b50fca82b543fb922a586ae8240c2c061fdc9a52c30443f1124a58bfb85d5c2bde3031055b48296191222a1066187e246ce20d1b0f9285a7411220c711da24b4962f160d289a92c2fcc18160a7304798216c11363bc49f12ccb1462121eaa9b12c29cc19152625848885942744b0b3d1512ca64414a5322596e48322a444b0b5d0f2987f8c18262425866982cf42c2e15db0fd3480961a3a0c5d0bc6824b26f8b17110f6049f1612221f889de2ccb143d852bc58aed8585a678b0c17066948f163bda09ed06c74b71615b617469ae2c2b2c10b637010fa94a71610fa0a4098e2c2a243ca60a49065487e7415a20cd3058e87f82658b16b3181048b1614e60b5a9e62c2a2414920d7b0f6d87cec172128c5849887822618b0db51198878227e8b167115104bd1619aa1f009ba2c29243d221ed09da2c34a414e6178a99a2cae0418ea15db04e34b5162c8e0d4705a382b6c17b61fdb04bd87aec174e21809b22c2a2410921e910f6887aec5fc20bdb1cc24b1163ca6097b0fbd82b6c3fb616470b538785c2e2a095d06128ee16173a0cd295c2c7f8c18a533858f298594c14a617d305998334a4b0b0ac90fc44e6161a8e0c250b8a4c6161ae6218585cd85e4a7d0b088915c88ae026d0b080105448336c12f632858b408338414913c85849187f72590b0d7306d582ad2490b0b1b0f614e2165b921ec29442c2ef410361e73058d8230a5e0b1fa104574dc162bda1eed0f9f4ec16191217a906d487e22460b28c10f844f4161aba0acb0af587f743d062905972485f62620b0d5d05418230a7c0b1f9b04798222a6c0b0d1d0524498161a461ee91b144a81614e61eaa9902c94443d852205868587822780b0aed0f2a831d2680b2e4104cd490162e3a2ad09c02c5b842d01280586448c5e42cca3d7916fc8340414c216610b6b8f72414e6099b19e44b7e66ce20c8b0b458262c14e60d7304798346c13360beb0f2d85e4c3f263bf106ae8230c150616d30fa98798c51f3172f0fee4c3e612ba20f98bce829227ef30a890f2987a94134a0a49066987dec46f31fdb0f0b4f5e61aba0b690bb487a5c6ce235a105454c5e61aba26790b0082b7413ba3d18933cc3574577237b91a3c8b6e43eba16dd18ac4d1e619120a610b3085b5c180238691e8c8d744551137b986ae82a0c1b2e2db895dcc35743c020cdd0f6e8a0625b730c891eb8858243c1221390f18835241692386918ac8bc243e020cc1056085d047e921e63199c882e414e60acb1b9c82f624173099b0fc985b4c76d1373986a58216c3d322b39842187d4a667320090461829cc16360acb0f3982f6414961de9191c484e661b22039121c8b8646c921f53160c8a96264730d4b0f4c8f0e612b208c31a1cca9041995243992248a42478122f290f80480e6485235d906e98296446e20d4b0539824ac133617c50f3c87e4a6bb30c8906ae8b86441b20a7306458352c159615eb05ad87e243d321fdd0f92828a42c5208430fec87d4c19fa0932986cced6442b120d98b958266c13ca1f9304528fec276b30d5d1f2c829cc13361f93055e8c5645e122a8914acc5d043e0131599fcc8aba242b32c091f2cc322419160acb0fc487c9444112a598fc98266c1b360b9b0539879cc1ae60c8b06ad822ac7d1209e49fccc35742c021e011f4c82a0c1aa608c3068d85c6c14e60d730b4d85c2c1736160911a485e4a7d330d5d0fee8f5c42bd61deb0b04829cc3ce60cc10b38829c42e82099b0b6587a6c6e023d489f8cc7e4c13360d9b0539879cc10b60d5b118cc2f4c3ea53d198f278a0625a330a870b4382b6c3db6097b060b8791c45822188970cc322410b61e5b0539823cc2e56098b1bb44f0663e4a1f88960cc588c13a61e23127487cc250330c8906ae8eba41a020a610b3085b5c3d121fdd1eb88bfc42bd60beb0f04829cc1ae60a0b04cd8296c3f261f530b118788c3e613ae98b978aba61aba1f0106398dac414e60a831004493a619120a0b0b05829cc3ce60c8b0f958dda63f121f2504f24eda61a160c9b0f04824c43c6216a296b4c32242e36089b06b9823cc2e160c0b0f04835243ca136699d5087c024cd30d5d064a82a542bbe168d0f9b834442d86214106064e1a61aba175d0fae8237419ba0add1f648bec46d6216090f04882a419120c010b38829c45e520b49165487e4c13360d9b05cd829cc3ce60d73042d8356c115635b09654c357414460abd10948d9244a5217929054c365c3e013f2985dc832125e530c010fd88c0a24e530cdb04ed82b6c2bb616a70b0b89d025a531e9917804d4a662121f529294c7d4c3bc60c5b0f3987a6a42530b9b06b985c6c77e136298fc982ef41b361e73040d4c8a619120d890f92822446fe21f529214c3574157a178314244c0a6191228f10fc44ff261b6a39110f614df263ce61faa93e4c282c13362bf10fc94cf26551223f091e4ce6843ea53dc9856585f625b930a73068d4d7261336) (ReplayFast.packedGroup 6 0x397d0bb18358c3fba1f5306c18a9b47e320a650ba489e543c11337d94be85e4c13360a730639830ac72fb35bd04824a5f61aba176306b18d1f43ea616d3051187f742bd60a73068d8c85414ca25bc9a3ec357410b60c5b052d829cc3ce60d73068d828ac12e60beb0fee82af44b7a0a6505028d6f614e21f0092dec24343d8539bd8b698230a537b09b904e58372c17960a7306b985dcc13360a5b0bf587e4c2f2638bd0fa98358c617938bd85118fcf4617b092f0622878ba7e7b0d5d0bb18a3e26e7b0c891f0e8d9c44c7a08790fdc85b143f261f8904cd87e6c14e608f304e58222c1b7208710604498f619120d5d18ae8cd741ac6351d0b9285e4c14e60d9b05cd85e6c18e60c2b0f39835cc2ee60d050fe5822ac13e60bab0438829c43ce209e50fc48b4b43e7208b9065c859243c620921047c82c8c3e021f15044a832542d9e0bdf0fef87cdc2dde1e6f0650835b4156a1e0d1bf68ffb266bb1f1f06dc8272c17960a730bb98266c2fd6296c98aec89741b7209cb06e5829cc1ae6099b052d8ee243f25225d8644835746a3a0a730615857ac10b61f530f1187e4c1b360b9b0bcd87e6c3ce60d730bb9823cc3f9608ab0b8d827cc1756088b047c878c43f120b2504388f2041a0a1609065c85d8c413a0895064a878041942170d055a482761aba1fdd06c18d8a47e320cf50fa14ac761ada176d0f9f48c763ca60c17048b8ef326a3b0d0b04cd87e4c2f260a790402830227c3b0c8b0b458262c14e60d7304798266c1b961e5b0fc985e4c1b721e2310664a0761a3a37ec980ec9cd42f3a27289ff6ce6045b123e2c9bf6c24745fc127ed86ae85a2c13160d73047982fac3cb635ed9f9887f724bdb0d5d04cd8366c14e61e730af587f2c3fba0d2305bc4ebb619120d5d0bc98266c1b361f9b0539879cc11e60c730645857ac18361fcb044582de41af20d230f1887f743f121f010fd885bf41682160894b6c35743f26179306918798c3fb9366d8b928358c708238cc9536c288c1b0636291f8c833d47991346d869185d8c3fb9386d86448322c18563cd50fc44feb63ca609470b0b8bb342e293bad864382e1c1772088491d6c35e43c621f8896d6c334c2f4a171492d6cb8442c8d39ad95968322a535b0d1b0b614c6b61ba609d312644fab63c662ead8bc98dab64ba216c29356c34e42c7217fd0f214cab613161f889156c2a2461220a4906d28b44476e938ad979682002515b0acb042d88632415b085b0fa94fcb61886232c9796c7b4413a216911c024ecb610b62b2d96e485b0a665b258d042d48cb63d8634390b2c4b4b61912099b1ae4829cc3c6239949896c29cc17e616509f16c20043da227b50b4885a02745b0da50f4885c547aea1ed09e16c322c13160a7304798266c3cb61f930bc98588c57992fcd84f285e4c3c660aa49de6c32cc19a52bcd84b187d4a679b1e53043d829ec15b615db047d8305c128e16a90b8a87e745d9b162506694db361a36099b0f6185b4c3f2532cd8b0b8b802459b0a89066d82b6c2c8e24cd8be485c52719b0c2b042d85814419b0d630fa94fd362f920a8897a6c2e942e29374d84008794c11da27350b40822c41112087b146087c7415b60b9d19e24c536151216bb05bd8dd125c9b1e9105244d936100209db053d85a042d620d089126c7f245c213c4d8f118e6343f26244d86cd879cc3f95284d8400828843f820b389fc6c200415121ed104e885a443d22328499c6c20043da209d10fe082e042d01258d853985f2a731b1f850f1187b1416f1218d905087d4a7d1b08010f84822242ee23f009d46c2a243ca617290bd287c2410f60adb060b8e236123a0cd29446c9c342d85308d84728319414a20bf305398f7224e1b171b1706835cc12c621849186c346c2e36089b0539835cc11e60c730645836ac181621f49706c346c2e360a7306b98216c173629d10fa94f03617b61f069606ca0341001340d8af4823e2481b08f3060582942501b0a1717fa8585a401b1f55197a8e3c25feb1edb0aed833ec13b6168119fac5dc4132216a89efac57ac3fd60a73047987aac3ee632211032487d63e0232211d82826d4118216509d7ac2e1455eb1f630bc94cbd6590a171a917ace28479eb0a6319304b3d6196e1ead0b5b493d6175a24a49c7acb9d4146928f585448d8442bb60a7b0f8487ca42e523b7584ae85c54174e1fdb05a34f5d61a8e0bdb0f5d4d5d62e52171492bac7ebc3f0a1e2e94bac2d7412ea2e750bde82cf25ceb0b5d063a857f412e93a759cda8200254eb1f3f0556822fa44eb2f091b584f1d615120c170f0b82b6c3fb6087b0fbd8292411620a5d04444ded63cfa0a4293dac2b8413a13bb58400857b411121f0904ae831042be2162d063a4e6d6170208410bac4c6d63ca6097b06bd82b6c3db616470b538291c2e2a095d045987e92596b1eb905174d2d615120cdb04ed82b6c2bb60cbb05bd827443dc20a48939ac2a243ca609db13948576c173a2d3585bd8585c7c01253584dc85812726b2b311818822ba626b0d4b05658b4a27c6b1eb90b1b4b8d62e6e1eb90b37498d619120b450f6f826cc13c922358f3887d8c2c123e050bc9490d611e61f9a9c1ac32b4155d28358bdc85be2606b087b053d879ec15b615db0fed85e9c182e09a7040b89b927bab0c8906398322c4bab34a50f804e7562ec20c430f2c4c7562d8e09c706e382b6c2bb60bdb0bd38305c134e1fe713724f35610e20b2505024d3561aba39550fbe8f95251ab1f01053887fc241ab0a5b19624fd561aba1f3d05614dd562c660d2893aac35743efa171895aac2fcc10160a730bb98216c195632c504f24e5563e0217190b39885563ce61e4a9f2accf043e012e558b238251c168e0adb0aed87f6c2f4e0c170bf382e9c4dc9245585ae85f6c452a1fdb0f8185c0c5f2b0867059e4de563ce60a2a93cac31cc622a2b9584a087c02672b1f0106508f65618e60a730b794d65613ca09c50fc44e65619161f8894cac30642df1319585448336c13b60adb0aed821ec16f60889194ac27241491))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f6b0af58306c3f96088b1b38836344c563a8b0532835944bd52deb86c782bb4171d25eb86448ec2c46d61e231bb58b24c49d61f6306dc85de43c620bf10f8087e243c8234eb8b4e834a249d72f6b06dc85de417e21f0105a087f325ed71e7106824ddae16c609d50b7e87f343ce22a6291b5cc8ac5e553d6b9895857ac3bd60beb0bf5829cc3ce60d730bb98312c2f96090b047585d6c14b60bcb04b58ceac3ea60d8d054e8258c12660dcd0be6821942e4a0ca505608fb2c1ae133ab8f1187e4c17261e030fb1836e42bd2398c94d5c2a243ca62b8116a289d2c2bb60cd304ed82e946616171504ae85f243f3a2fe105248f8b46157097b0f1282b6c2f0d2f2b958e8dd2c74561f53042d8296c14e60d7304cd82fac6256392b85ef82bb42bbd312b86ae898ac3f26179306918e7424c573a4b06ae4e8ae10fe0aed0b5f4c8ae1aba1e5306a9828cc19a62e4b13a58ac746e960963054e8fb2c13360a7306458272c3cd61f6b0af582d6c1b1a093306e68a42c13aa0d230fee4fb2e6c9615eb0ef582fac2fd60a730f39835cc2ee60c4b0b9585d6c2d160a5b05e5824cc6ce20a6518a54dd2e609608be93a5c982c123a097b06b782b6c19763fec96a5c358c10e20b930604829e43c09314b9d458b62c3c0615e89725c247417bd364b86ae8a5b474971e03050187f726497099706ab85d5c2f2e3f8b05768d80449e5284b9839821da60972b1d057685efa7f170c170b0b8785c15b615db0fed832ec13b61f7b1fc64b62e191209e51f4587d4c2e4a0ca506dc88eb27d171e231cc682e4c2ff20db89d45ccfcc3c461f9305cd835cc2e361f8312de4922e3ce20c089c45c26643cb1288b840082d743d2a09950eef85f7c15da33449d85c582466e22d2c9985c5a9c1b4e0adb05ed825ec3d763f8c9c85cc64c3f25290b8644821942e4a0ca513f94b82e12c60d63054f4982e15121e530f8e830cc745a0a489e05c7a6451592c0b8ff682f4a68170acb042d87d4c114a17d89805c32246ce209e5069287c944fe70db90fc4878c42ef133f398c98d7cc14e60d1b1a414d7ce2bd6085b12614e7ce19120bd10fe885de243e71f93122685de25de71ebb0f684dbce2f4e0adb05334ebce3f0a17929579c7c043d3229049179c32243e8a0db89679cea8c2e5e28f29279ca0747fd938f392028e2b251e70d5d135987e4c13360d9b05cd87e6c14e61e7306b9823cc18e60c8b04e587f2c2e36088b153985b5c3c1e16dd18828d9c43e722c929539cb6cc5f6630731a398365c48e534738f9c8a98a48e72a6316dc835043e013073864482f442fa20c0897d9c2d9467662d93047b831142eed33b386dc8d9c416f23ab296d9c79dc7366091910544e6ce43661f3905728b24a43670d971b38884cc592536b384dc878124d67269312594eace18ae0c45042b4cace12ba22b38bce8b85279670d5d0af58216c6bd924b39ee98365c617a1e7704d7835745a6636710645829cc13361793067e8358c4fd92d3386ae8d0cc19fa0c0506b18f8cc4267161915744f8ce1aba3113051182af43ea63409062d835043ce61e4b0b8c4d0ce2f26099b05cd829cc1ae60c7304e5830ac10b6171b04dc8db8c2e4a39bd0fa94f74e1aba1e230691826bc5346359310a988d4c19fa210916b885b0c2f26099b05cd85e6c54c60a7306b985dcc3c32085b0455827cc3ea608a504f2879e43c121f0d0b868328246a70d5d0fee877ac3ce61e4b058c87c641a823f9890a9c35742cca0b6516c98be4c14e6099b0bc9833f43fba1deb05f5879cc1ae61e4b0b4587c641802367097c9c32241916164b1b38829842cc20c011ee4834625b272e9306444d64e65461f5306b185e4c63270b9b06b985c6c69052e9385e887f441af126938f9c82b9414ca0d650f3b826bc7e252c9384cd87e6c14e608f30b258222c70c617189f89c357478261e2305118365c617a31130bc98266c14e60c730af587f74522709190f804c44e1aba0cfd060287f742bd61deb0539879cc1a161e4b1ef14f04e59c60d97185e835746bc61f53042d8316c14e61e7306858266c3c961793067e830147bc7171906a0858226bc70d630bc98266c14e60c7304e5830ac137236e39ade878124dc70c890f808328414c21e6106868303259c72b630fa98ed8c1ac617930fcd823cc111629630ffc829e418113b6390b18357256c70d5d062d8ca8c3ce62a630f2585e4c19fa0b1894b1c357460c62163953185e4c52da0cfd0ef58855416312a6384cd87e6c14e608f30b258222c1a32386386a0833042c1130638644835741ac6179304cd897b414e60919057e831cc10d61f01053087984121a0c0c94d1c5f2c3f960a730f39857ac10b60d9b12614ea8e3cee0d9710514ca8e1aba085b052d829cc1ae6099b05f587e4c68da17929051c26bc57fa2c030b978f88c6ce20c8b0b458262c7c3a0a7306b9823cc789a099b05f58796c49853e2386448e70c3f26099b06cd87e6c14e61e730479831cc1916178b04e58216c3f96088b06dc8f13416f21f53043285b143f121f010fd8858243c82099d06944e70e18460b230f118348c71860db904e58372c17960a7306b985dcc13360a5b0bf58930e52da1f529c61c32244286179304cd87e6c14e608f306458216c16b6088b0fa98ebb410ca16c50f3c824cc3f12162906044850e1aba378304b18798c3fba15eb05f587fac14e60d7304798342c2f960d1b0b4587dcc3e5e094f1541832ba6f070d5d0fa98216c14b61e5b0539835cc11e60d0b0be58346c12e60beb04c587f743e5e094f065782d8c55070aaf06b68920c1af20d651a41c24342d852483840083224151216310f1887c043f1216410fe487ec42c12092119988bac42c6e08af0b468c074730216810aed879543c4e3345066683474145a0a4904ae8f00e4d42097a9601c77e42e5e373d1e268d9b43ea6085b05398266c3f2617930bb18d1f257fb29bd185e85cbc66fa1f9304cd87e6c14e608f306398322c185615eb042d8e1b411163671167e82194178a38cc967ec32241aba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9531a8787e0c1aba1ec3068d85c6c14e60d730639857ac1b563d0f8fee85e5456ad350f8644835742eba16c3068d82c6c2e361f1b0539879cc1ae6177306398322c1a960acb04e5830ac1656086b0f3587dac3dd60c1b0b4d8582c17160a4b066587f2c15360d5b06d5832ac5d620d8d0fc1823543e0209410f20835042c1a16fd147b82194178a1ec50fc48c4542d3a15e2947bcaddc736d30f79cc08fa142bb60ab104ed829ec6fda234695bbc235419120ab50f80825043c820d410b7e8a1dc2bc60bcd10cb85a743eea0b750fc489c043cb20bd30ef48266412f21fd90b3282b2250ef33b70fec89e54140a099916838796418f20af505e94cede19120b25069287e2413321f610f2c4e6de3ffe08d5055a87c042bd221970f208350416ea160d0b7e82f4c154628b70b718ab5c164a0d9c945bc32241b723ed706bc827943c921730939bc3574136634d70bae8bc2446ce095318d68db3414e60c8b06a582b2c1656086b0f75832241aba16c3058d85c6c3e361e7306b985dcc14960ccb05cd832ac2f261f93047e82d8c19fa17630b698788c3e021de90f208ab5c7dae2701168387d8478313ed7864487a6417b20aa504948583255af0c890fff827942c1a0c2906ce4d35e1aba379706ae8f3247eae0abd1b034fd5e3d863c090b8d835cc1b562b57855a8cd5e16821f0091abc32243ffe0cc90b0e4d55e1aba1f531b66829cc2bd63cb30fee87e4c4ba22340932bc357410b60a5b0539835cc1a36099b05f58fbc43d85385784728339412ca3b96902bce60457221f0897cbc35746f2f1fdd1596857aa772f28c9160b8965c156a0b4116cbc7c046b2f2b2d06394965e126a1795194b8c65e2eea21978b618346c14e60c7304358ea5e3e021e4106064ca5e1aba1ec3068d82c6c14e61e7306398322c10d615eb060d85a6c10b60b8b054d8356c3e021fdd0f20835042dfa0c890606858343eea0b750b1987d4c17a60aa304c2859e42bc60ac90b4e87e22582f29ad0539831cc10d615eb060d8216c3e020b410f2083504156a16c3058d879cc1ab6179512f34d79e1a521f8892f3c35743fba16fd06498798c3ea61f8305e982dd418193ae7840082d741112087b063d829ec15b61edb0aed8336c2f4e0c3b0fc38251c2d020b3d0b8a8c8c414813367918685b0a46cf21090b614f59e2e320d0496b3c357410b60a5b0539835cc1a360beb18884f99e15120b5d06a187e7419523fad06cc89ab244cf3a8d06d287fba58cf0d430f0e8263248cf0b850bc94e19e15123aa70524825ec3ef60adb0fed85a9c3c2e23a704ae4ce9e16c20ac891d3c9d1c3ca53da785ae8d29c3ca535a785448779c714e2e1094d3c2d743ca616530629827f410460b3305894ea9e100209db053d87c241112177118a04d29e3f86082306294e29e151217e7040b8576c3fb609a70f3d825743e521f089593c200415120b5d0f298d8442bb60bbb053d85fec2dce17e7117a87c24111217710f9487dc416520bb104ae821042d4e1ea7056d87b6c3ff60d07060b8581c19a608d905cc8b71c678f0c53052987ef414c52dc78f2982f8c1a661699059c4a71e16260c5298e3c200417020bb10f0e82f826d8f0a8905038581c15b61edb04bd831ec3c8e0a491aba87c22718f09c904444a31e17920a889863c7ebc1a8a0a8e9fa3cfc845b9231349ba3c576c2fcd2747848e8233419a60b33062948d1e671a1f089ea3c2ca414912d478faa8c51a6a8f09c905444951e3ca63f8b18f08981a628f378710064851e15122b811f428a3d42bb60a491a5a829ec12f61f091623c2b6c1976338c9223c2a247d0a1f090f648ce347f0f1e5306198bf826f0f3e25055a49e1e19b6097b15804ae1e5d6236710b5a82e541b1a1f010b3887f342c120d8504f14861e765a1f529f43c346c2e360a7306b98216c17361f530fc985e4c3c4630870fe2879bc7e0e0b6e9843c587c1a3e3f0785b18f2ca5e0f0d5d062188cb43d8609bd11e88346a460f09b3170687b0a5a0f0c8904ac8596418c209989483c31bc3ede090d0591826cc6c0f36ad0fc94981e745a17151d328351c2d220bdb17794b01e1b320d070bb389ab2700f16a719408cc2a600f2b8116a288a6c2bb609db064387a1c3e8e0ac704e38209c3c4e1fa70b3385f9c5df6094f198589b94115d2efb85448794c4db6333b0669828cc174a1715066288aec5af62b7b0f538369c3db60bdb0fc387aec3c4a0dc904e84adee1512095d0be487e744eb52d7b840082a2416ba1e531b228209414922fe104bd835ec588a09d1056d87b6c3f1a1e3b059385a9c160e095d0bf687ccc7776089d1c56823a419d21e389dddc200416ba1e1d0ff08320417021f8106668308c10c60b3d173a82efc137e085f0b5f8acc413660c431f8c48aee10020a8906a7825bc6616095d0be482e745fc21ed104e885a442d021f811c7a8cd12667708010f2982b4c163a094f048e830cc4c1617d30f8e85c5412f616a5056d85ee43c760cbb04e887f8417021f810bc0857e47fb6375b045c8df6a7fb70c0304ba8acc26fb71e2f0fd782ebc47b52bdb84cc8fe241a3523db84d985cbc73b60a5f043f8cfca73b70b230fc982e6c1ae6171b1882834bc67e526db8bcc8cb6c123a3b5a996dc794c19a6265b05d2821342e2a1fc514d5829dc159e3d9b0ba74bd6e14c60c529badced6c145d275b98558292276b7265b11ad8d56c139d235b9f16832ec4482260a9aadc200416ba0d430640828f43c7a088304ba82c7416a9265b85ae8794c1a860cd31acd82e942e2a0a2517f087b4413a23e2d13da85a442bc20a3d0f1e8273c16aa0883051a829d27b37324b04a78c26a6b370a890f298334c174a0b9d0b8a82574144a16a717f082b6c3da2097b172648a6e182e1e17056d87f6c197616a70fbd8860261373f8b1b008a6ac6e0a2b1d1d158dd2c72562deb108d8c46c72360bbf0b7687cfa72370aed04f6859fa623709b3170d4846e14fe0aed04df4b86e7ad6099b06cd87e6c14e61e730479831cc1916178b04e5830ac3cd6) (ReplayFast.packedGroup 6 0x221f1d96836bcc3814421854487c2410f60adb04bd87f1c124e0a490bc685e7416595fc18bce82d3416594fc1840082a242c8e1e4704a382b6c3db615db066d825ec15ce0a7b0bf3822243e120c53107f85a042ee20a49065882ac414c559c18f84821ec15b6088704c38fca2c38343810bf285ebc9d815ec1844494d043e114ec199e085abc10020b5d0fff9d30411d20ae90fe7821cc6c020c2f050b8947c3db61f4f06c382212e9834341197f821cc6c020c170b0b8785c15b615db0fed821ec13b61f7b044487c24707e534135a082dfc547e099ebda0cfa3419620a48b5a0c947c5f2e0b63054f54d0615123a3f11c050d063ffe49410f57821cc2bda1eed05df859fc5f2e0d5d047e8fd3c525d494186ae85c4c4a3e2f97047e82d8c3cc616c31fa7991046c0215ed047687bb43cba0c17050b8585c153e17bf056d87b6c2bb62e0d065d8361c13b66040b220c7ffc15ae1e7f067682db4157e75810fdf54106102216a8b020c95d41b2e67810b428d934d70208991c9a858bacf030801067887dc478ea1680b5c0c20042d0a364d041087b442c6d43818bd797602fb0308910fc457606f3021fff2ac087abaeb03392f04da556062bda1ded22c0c89bc115d79818b579a602b3031f851cf75a606129e5180a4c0c7e24164a3c80a8c0cf7fcfd0232fea0c0c250c46397e81bb408be5abd03226f05df5ba0644de089ea740c9a8412b9768186ae82df411fa16c3068d8226c14e608f30645821ac18166c812a4085d8c3f5d6c818644829843cc20c0caa40c89bc3f5e08010f2982d8c3cc61f53056999004fa0263010f84821ec15b60cdb0fe38249c182e0cd305579d004173a1681059687ac42f196301855790c062de2092ebe80c794c1112087b053d82b6c2bb60cdb0efd8261c124e0c1704a38917c19a65a01059b85adc134a16f105ce9d0042d0a231d054c828e46ddd5a01840082a24760a0aaf049785bc4e80209a50b4085c542f92349eba00c2e743faa1f2cb200c20043ca6089f045f85bc43e12087b056d8261c118e0927060b8334c173a09a50f9685a143c420c349effcf4fc67823b7f117f887fc51fd29ff8aed8276c671921ff97cb82df42dc62f3f1a5f87c24707e0aae997fc7ffc3d5d22ff85bd8576c61fe30ee9a7fc5ac43c5d24ff84448e0fc3e1128ff97bf8222261ff0b7d17cb483fe3d6216b105314bdfe1aba34bf05be8de5a76ff080106ae8be5c16fa08fd187785b0c7e9e15db0b5d82dec128e1f27179f8d2fc11121f091bdf891fc2d020cf1044f8315c5f7d247f8544822c414921f71044f8315c46192fbf9910826d26f7f0801054487ffc4b7e1681045889afc14921f710b4f496fe10020a890fe085dc419e20a49059b85b2419a126bf85448e37c11620a491b0887dc4151a0b369a5fc2d7410f61e7b056d87f6c2f4e081717b74bcfe16ba0cdb0bed82b6c3fb61de704338bdba7a7f1fff1c2f8b97c2bb60b7b04a387c9c45be08890f84880fc15ae3bde9d1fc7dc4433d2a3f86ae8b17c2dc61f530fee87e0c710a15ea9c1fc200415120af114cf480fe10020a8910af8323471be33de9defcf77c7ca92bdf84598217267bf16810bb88ca527bbf08010544859042d0208b1052487dc411e20d5d0b618346c14e615eb0fee8d17c125d22df8f3d8cd7c3fb61703040b8294a71bf0a890f29822243e121eb10458829242e52171515afc30cc1139335f85ae821ec3cf60adb0fed85e9c102e0b3d0f818294a42bf0a89181a8fbba5cbf0b5d066d85f6c15b61fdb0ef38219c45ca0a52962fc338c5f2d345f8b7182aba48bf168d15c04e17e2fce30ef0b818294a40bf0d250fec4fe7e10020a89060b8585c3c2e0adb0aed87f6c10f609db0fbd822243e12299f8b40823c4433f08b105244fa7e12e20b25188a4da7e19121ec51e4087c8c2ff20b250bbc82cc43f11349f85ae8222410f60adb0bd38305c463e0b3d1b008204412aa0a5104b08eb9a463f0a8904bd883e46341351f8b08830324a3f176317cb4e47e15120cdb04ed82b6c2bb6087b05bd8987e11121f090558823c41491221f8f4283514148a1e4517cb85b0c1a36171b0539835cc10b60b9b0fd785d8c3cc61f931dc48307a7bdf0b850fc2823dc690217769cf7c2d8c12c62c6e98f7cfd342e2921ef857885a027ddf088904e48d8426ddf0a890f2982dec15f609470b0b8334c174a0b9d131085c547e9a0a489877c2d743f4e17e717b7c2cf414a61fbd06294edbe15b617a695b7c7ea414a1336f8b1085a0246df1fa304d88314c111208170fed879ea52df0b0506328241242df0adb043d4f9be12c20cd09737c28cc3ea5366f8f618ff242e3608a106b987bca44df0d971a374f1be3f061f529637c995c6aad346f86ae8d6bc150616830aff8330c13660d1b0b8d829cc1ae60c7306d58b6bc7b5f2f4504da4b6be66ae21969ad7ce8bc3f5e09b31597892bc6d5e08d51fa78b23a6d5f0d5d1fa78cf042d860d1b0539857ac3fba16bd15ab492be659e38af98578fd3c136930af9f9787b547ca93f2f86ae87f743fd608f30fb98bd12565f312f0f6185c6c1ae60dab10e7832bc725f33571497c2e541569312f8639825cc7c5f0a7306b98346c41aa1ec29d17c3574109a334f15678f73c405e32c50f618c8141a3608d511e8480be1aba085b052d829cc1ae61eab05f5826d4479f08d50fee4f73e639e32c5042d829cc3d56179506da4c73e2f2a3fc890e7c26cc3d863205068d829cc18e62f449567cc33c599d32cf86ae85af47e9e0db49667c357417061fdd0af58f70417d530cf9fa78235413693f4f8f55836ac14e60d73042d85c6c6d81334f86ae8e15c4e6e284f19628216c18b60a5b0539879cc1ae61eab068d831ac12e60beb1c2787f7411aa0cc3055a85dd4752d384f85c18330a509f0d5d1c4789a3c3d860d1b0b8d829cc1ae60c730435857ac1836085b06d587d4c7a1e298f846a87c043c820d410b068da3e2c6616fc9347cd23c2d86171b06b9836ac11aa2c8f98cb82ad2691f0d5d05c18de5a711f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x352505285f7c63ffe0aff0f7f82b5c2c1e17cf06af830fc157e4cf105f75a7c63c460bd2a4f8c794c19a61f1d197f587c63e12087b053d82b6c2bb61fc704938251c2e2a32ff317897f443ca608b30596834742f1962f18f2985ccc5c017cf18af7827bc175a081ea678c7ce4506209b70670920c289e33b0505285e3c6182e3f9f056d82bc4e1e3087b0f84543c61a861de10f7082632fee308d5040657dc62caa0b3cb7b8c5a342c6d4f719b568364aeee30c8905a287d14143e0b230bbc56dc617be0bad0aef52dc6eae208aeb9b8c373c175a1eceb1b8c2ffc14fe0bad04df575c63dbe0a5f05d68217aeae30bad0657555c62bfe16bf05d6821faf2e31e530b99945c2d2e308010b238c104128d517184008794ccf621f09043d829ec15b615db066d87f1c124e16bb04a385f1c2d02171505d2822cc165a1f2d0bc6830843faa0d1d0fff8350c15fe1eff056b8583c2f9e0d5f061f82fbc157e1f391418826dc19a21ed104f087a32cf630801054482bc42d020cdb25d8c2b6c10f638c6a9d8c5e9c3f4e0867056d8576c3fb6087b05bd85f6c49fd65b18f29829ec697e15db0b998804293630b5d0f2985ccc116634bf0529857f43e596eb185ae8594cd5a20b3d063e8a7128d630d051bca8316ab56308f305c18f59295630d1f06568247aa5630c89064587dac3f12169d06165b2c6164a1e04a658c29fc195a0d7eaa58c297c195a165ea258c2adc195a16b6ac58c577c17be0cad0fef5c2c6e0a250b1b7188cbfac16343513d9899d443ca6653104699ad4417c64fc117a6858baf66308010440822c41112087b053d82b6c2bb6173b0b5d8251c2f8e17152618904c2ca6341312fa8820042c5e61310b408276c2bb62300b098c33c48da141318f29822c49ea20888b718c2004cfa2088104588222410f60a7b056d8576c2e760c170b5d8251c2f8e1715363097f4498630a8935a882f8c174a22df05e485c74e062483185c883342e0630d4304c6540c619120c610f30936442f2d5fd197008794adfa30b5d06098294c3bfa0a84b3e8c2a243ca6675127688234cd6a20be327e092e842e2a0cb104d282e941112087b063d82b6c3db61ffb0443827ec2c0e168706b382e642f720bc90b8e9da4453294ed18f2991b44470215db196651b46b9a21f1d256856b46153a6620b568cd18416b94ad18f299f94419a60ab1060b885bc11115cd18f29832c41112087b063d82b6c3db60887060b85a1c2f720cd306d1827e2c1a308010b408ed242be15f518f2987c249ea3087b3ba8c2b6c88c15751950282ad2cea30b5d041e9ad443e3a6a50b5a8c2a243ca679210b999a1842e294351ac3085c54d8c27860b6a8c20043bce17e7040b82b6c2bb61fdb066d85aec3cf61681116883342c2a3094b0b158f59afca30b5d0f298334cd4a20c170b0b820f415b615db06738f3d2d4a308010f298334c182e0a170b0b82b6c3db615db043d8279c13b62381187787c2443de0b12b428c7a8c3e061652b828c7ffc6a8e0889043d831ec14f60adb0f6d8576c3ff60c170b038359c128e171524c898e4487221eaeb1c8c20bcb821439185c299642fb230c430f618d0e43cb14d91862187b0c9bc20bf4b2c8c794c3e3a0cd304d2824bad323168d0457526463c9e5c1125488cbfac3231e5305d285a9419a617b90be9827e2ed230b5d0f298350c19b2175904198ded2d523083905cc52a46d8c21e0d224887ce411720d750f2987c7419a60ba505cc9004410dd4491a4488367c147e1e3f2df0522461aba609104e18d81ac1236d11064482d14118a175f3b8853c467e5a166ebb88c794c3e3a171d066982694174a36ad0b8f82e643f2617930bb1900445e0e166eb688c32241aba6a110b4185b5c3c1e310511378346c113616bf0539823cc48be0c730645821ac18160db70fc48ec1412220c0d19ab85942d4230d5d0f2987c7419a60a33163785d74f9c15c118fff8223c3dbe0bff0aff827fc3fae0b3f363087834cfc20d7537509ad8480230a8905ae8350c3e3a0bc92af08ded42eb167e18f2987ce4aac2081eadf0c794c3e3a0d1d066982f7c1466230704c18310cabc21e6ea6f0cdf24163575e19fa782ad2abc30a890f2987c7417920cd3066c82e94173171e186ae857ac10b60b5b128487f72bdc31e2306919a5829dc31f930bc98348c984166e184cd82e6c14e60d730645822ac760a09e4a970c2c8c3f262ed10b265f3863cee4c2117565b386123e09231b035d38619120b450fa28297c143e0b2310f95a38644de1f3f045f89c34422160e1864485b0c1a360a7306458216c16b61f89349087d4a8ec316c3331096d866a520d1ab5b0c794c1112087b053d82b6c2bb61ffb060b8251c173217152ab0c2e945c01656185c287e14dd0234810f0f5a58646ce2f96a4b0c794c10f60b270ef382224b7420c52af30c2a243ca617c904e4834743e3a17152f108298c19a60c1904d28a0d2a4c30c430f1b5898610020cf10510824e43f496c618f29821ec51820adb045991186182e2e00bc30ce31c1511586185449a186128e15db053d8e31aa0c308011fa68d8446b4e15db05dd829ecab42088935108220470ce0bb0add0c5f4c119a089ca5d0c2a2413920d1d0444831ec3cf61edb0fed82b9c102e2f5aaad0c200416ba1e5304ed829ec2dce17e7187785a0411120c53041e87f4c41fd6ea1864497a043ede168d062187edc6a4a1ec30bb08346c14e60c8b0fc48ec14f9430911052857286ae4215db04a385c541b4a1ea52c508919c125d58a1864497a04103e168d115087edc3f123b050b618344416c2240d044d55c8613b60a7b1f46895d42f261faeb590c2a24aa4215db053d8ea9c3e1217290b8a8791c3db61727044e554863ca609470b0b8b6b2f2430a891a5f8e31ad2430ca5209052486151208172890c7f6c3cf638c6a090c267412657e218f918b02abc430a89063d87b6c2c0e0bc9066c598862d86093311628346ab4430c1d05e95a88615120889057c8314c3bce0adb3e10c336c12f63e8d0524530862cc6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b3231c998e656be1e52a31cc794cf47347d933ec8334c94730a330bf69e0e2a4731e5506669d0e418c61fc5067c85f841481743985ae820f43f7a4439851a859d2f0730b5d10c387e0c3d860d1b058d829cc3ce60d5b05e98308c79660ccd05be97dc2cfb30c330f2951f6610021e5304d887ac4177216810bb89f76418661e24beecc20041a8616251fd68cf343f3a09910610820843e9a16750f828a6441a264180b0ecc200419121745046287b7c2cbe173704d98dab4aab20a5f326c859bc7f5a44d90fce87ac42d0217710b548204413220aef167885b0ac9b317613ec85136610021fc50b128feb43f3a5f590f2a90d642d0233f505cc57d6610020b5d06668308c18c60d93041e87ef42cc61f630b3a85c7c146a16212ce050d661a861e550b2a82f8414860a19046c55566155a17930fc982d8c16462f0724acc287c3f8a166ea8acc794cd64217150569824943d4a3a8d06d285f4c106617b905cc99164b8b20a5f0f6f8597c2e3e09b3055699e62b8b3479922249712413f209b3342c59166100276910fac85e0417c16859864483574d2c239ad0bae9b3843f122c6f277085b145c1666e128cc59e666d5a3af4a3ccd6e64f7334b99222456e66ed223a7505f052e66136665991d3a85ac4b892684934b08a41c79926ce10bc189812cb330be105d89da443df25c49060c85cf4d2c151998b5b82adc155a36ad2e5057a66151208490b24924a42d661eb304d985d9419ca16e53c948cbfc3f5e7d292a5494aa4135e4d193d8c912641bae481904df51266115e0c890fff9206414c21e610bc4826243ea60c5b0f39831ac13d60a0d060687d541b3947199bd087f72f6330b010b8082c3c56821777042d8296c14e60d730be582fac8c314d1986588222410f60c7b053d9506415b61edb0aed85cec3ff60887060b827ec2d0e0d67057385aec128e17c73e745186615120d5d05ae8b64c73e60c2304de87f7416fa0b3d2a0c8222411621ec933a85506610f61e7b056d87f6c182e0817307452066eb526f690444821ec18f60a7b0f3d82b6c3db615db0fed85cec3ff60887060b827ec2d0e0d67057385aec128e17c7040b983a418467ce905d783474d5d269e906978cb12d3d30d5d042d8296c14e60d730f55825ccadd20895064a962c4156956e98557832bc195a1f012d74c5b54525d6ae986ae835a43ed208cf05a79d2a416f17ce984008794c1a86082506d185e8c2e2a0cd30b8e9864498620a4305cc82204bcc160e98f299ab447e9a65b117005bda619120a8906ae82d742c6208b1065882ac43d9216c933a882cf416fa7ba93d3487d14119e0d9f050f8297c2cbe54b120b48308c11466ad10fee9b5447bea1736a0b4c35742ef217cb0fe5829cc3ce615eb058d919a6709e1fdcbd34deea43ea6085b052d829cc1ae617cb04b982faca8d25069061192484d5a1546986ae82d3c2c3e0d1f048f92ac43fba1f9516a3541a61aba08f906b490aa43fba0dbd0f8082abc195e0cad0b6a9d782f7530d5d04e182f0c2f860b1f053f932c42ef2082b047985dac172a164cbad4c2a24f1e2538904e48794c1112087b053d879ec15b615db0fed85cec124e16bb0be38205c7e9a17150f8e8334c93620af1261852aa62d3a1f55040654aa615124bb10bd350aa61aba0895064a8367cb16275e0ba54cccb43ea554a9a79485e9c3f4e0867056d8576c3fb6087b0b2382c9c16f617db0444880fc3e114f29bc30821ec14f61e7b116f82b6c2bb61fdb060b8251c102e3f4d2e9485c52fa533f4d21a8574a616ba1e530b998334cd0a20b3d0be99ab42f2536929197f564a61b460cd2b494cfd34fe9149299fa69e722e253762904478203c1aee17771b568d5943f0a312abb14d1124fb9208ef069b9412418dd5a299b5693b82d4530c430f618346c16360a730f398216c1ab67e210fa9530a661920aeaba14c32241aba3521115087e242d861f2504488346c3e360a730bb982b2c10d6085b065587f643ea609e50f11830a41b26160d067e87b342d820bd4b1e4c21f42ca543c9845c828bafb9336ad2ee4c7e149dc16dc985e7822fc2cbe0d7f0407889ba8b9333c705ae5e726e16250b120248cbfccd920d1d30e4dbb2416fe08bf05d685efadd9356c905df832b42cfd56c98f568a9d2cd930d1d3e64935242cbe0d7f29649fd24899152c98f9c822e419726f48be64c7b7c17fe7f49226487ce411720cb92ba451326151209c90444821ec14f60adb0aed8305c128e5f48bfa4c783486a15f49a5a485c52de931def0b5b9ed2416dd5749840f87dbc3f6e7b498b468951c632a235aa5a4c2a24ea9238c6a9a4c7f5c2eae0aad0fab5f5263cea5d49863a821f416a94d498556832baea930a890f29821ec18f66c61056d87b6c191a168d0ffd8581c1ace1f1d066982e942fda0bc9068e82e64ed225031312497124949315ff04bf82ab410fd6249844785fdc155a080eae24da12488920aad0ef785adca0920b6ea224c7edc103e50490fb75a1261ade0ab70af7941261a2222a136c450126f1e261f1057894e242e2a0925197f8794cfc1216350f8e8347419a617332ac454e26128e69710aed9f62611620a7b04445b626760a4d89862185d8487e1558986ae8dd342d1a0c8d0f0697f44174a7a891218904242bba1ddd0b6b8783c3eba16dd188285fbc5b9238e4bd44c2a2414660ba53cb8890c411620889043d831ec15b61edb0ffd87f1c124e0c3b0b038359c173217ed05e49da44404a503105da829042dd241092b8482ebcf6115709864482d14118a4f10bd84c793c2c5e22a110c390c24195e75090fd750c26ba120d11041b5742619123669058887e22ea1316230fc187b0c1a360b1b0539879cc1a963dc906ad8be843d314109933485bbafc130a8924f882e94f2e208b10444821ec18f60a7b056d87b6c2bb6173b0ffd8581c1ace16bb05cc9f7c4d8c21e0d0bf682f241a3a171d3b48975c4aae263713e7887ce4a062483116989cdc4b6e222a1127a832dc3bee096f0bb08ce94760a366906218790487e3) (ReplayFast.packedGroup 6 0xad30be985fb47d2217e9059e82df4b72a6b950fd79ee56170a092eadcac26cc3f5d6b958fd795654eb2a4d950b2f8297c2e3e36ad05568abd29b2b1e4f24ca5d656982a0bdeaacac25fc620a1e9f252485c6c3ec63184a4cadfa54193e17bf0fb196b44430d7e95a34a8b82ce62a2f970bc98248c79923ed0a34acb59c3ea57a95be1082a22b52b080105448794cfa2a17290bb89ac842e2a08330b238791c15b61edb066d824ec1b76168118e38210415b17095854487dc42d4a2f88a04ac33142bca1fc50b128d0c4151225750f279b794a62a1f71052492c56828a097ab98ac2ab4155d5315be8a87ebc13664914be8ac200415120a4904bd835ec15b61edb04dd85eec176208810af85245615120b5d0f2987f243e52177105949f91415b61dfb068385e9c182e09170669828ccc1ca1643059e85cf4b82a0bdf2bd257056982a0a33380a530561aba0c950b4a87f7c3e3e0aad0fb18ebd4680a1fccb80ad3f942dae1f57042b94d246d5a59811d7953f96191216c3068d82c6c14e61e7306458216c1ab609af0fc487d4c183a16232ef2c7e0c17a56de58f6f8597c14be09b305569d3828bcb080105448794c109a09b10f589bd943e5217290fb885dc4165262b91d538b0342d020cc50b128576c2fda16db0bed8334c2e0e0b170f6d87f6c14660bfb0433895d468621e4f2b3282d74c1ca1643059e85cf4f8c960e585ae82ce4196608030b4c5bd9610020a8905ae8794c1492097b06bd82dec3ef60adb0f6d8576c3fb6164705838276c3f4e23810f0b85a04b34a17151426833142c4a25750669828cc2c860b3d0bf685cf43c9e34313e3295996191217450fa287b7c2cbe171f04d987d8c2d861e0513688346af8cb0d5d3bd2832542d2a1e57059f87f7c3e6e1f1f04d987d8c2d860d1b058d829cc3ce60c8b295882e2c760a33a6bbd2c7ebcaf4b0d5d04d985b0c1a36171b0539835cc2bd6085b057582e6c135e1fdd0fff8fa1c3ea60a6d05b18364c3c461e2eacd2d1a943ca569a585448794cf54a6625315c8292412f61f7b056d87f6c2c8e1e170b8a91a96174a388cbd52c2a24c94a172905949c51416ba1e5306a185c54d6421647046982b6c3ff62c06b252c200415120b5d0f298350c1492097b06bd82dec2ef61f7b056d87b6c2bb60bdb0fed826ec3df60a870b2382c9c2f760b07052387d9c190e0c070f0b83664cc7217150b5282e942be20cd3044087f04c4c217d31f488790c107a0c18bf12c90c485721e4f232285794d84a5344b312c794c136252251d538576c186608470f125489615120a4904bd82b6c2f0e5544b612c7f142c4a52c50f588200415121e53062e87d349b8a0a4904bd835ec16f61f7b056d87b6c2bb61fdb0b6387d9c13ce0d1704ed88e043c2e1681066985884f58a167506598a6441a254dc5840082d743ee217711d5385a042bb60cdb0b6d8239c162e3fad056d87b6c2d8e09e73d62832cc1a261ffd14c8859d2f58b0b5d06a18250c53220bfd0b3a54b1610020a8905ae8350ccc720b270b9387c9c114e0adb0f6d8576c17b6097b0ffd8231c3d8e0bbb059d8241c16ce0a4905cc82ec4638e177104208310411b20a43041e85ef4887153458544995141492097b056d85e1c164e66392aa2c26c492896545b8a28ea9c136215db042392516123a1e24b8a2d79147d1a0cdb20a2c2b6cfc8b0b27331c579163ca60c33331c87894194e1fdb06235191615121e531b639ae142e2a2d190b238791c128e0adb0f6d8576c19b6097b0ffd8221c12760dbb04fd8359c14925ec105cc9ac84c5723e8d0bdc82b4c2fa617ed2dcc96414f372570512ba9ee62d70b0a890f29824942e520a4904bd835ec16f6177b0fbd82b6c3db615db05ed87f6c3c7609bb0f7d82a1c164e096705238301c3c2e0b990bf696e64f37257053b828247413620cd31fbc828cc83f2444904d99c4a4a90a21870f628371418dd548590c387e0c3d860d1b058d829cc3ce609cb06158356c17a61e930f118224c6d660c1ebb82d6414a6095705864482d14118a1edf0b9b859bc136664d8b982caf7c3ca553058f2985fb4113a17d32dcc8234c15a679b90fd28d2042e0a257523cc5641619120c610530859842f1216d70feb87c5c2eae1f970fab94d241366308d14465181615121e53043d831ec14f6167b056d87b6c2bb60bdb066d85cec12f608fb0efd87fec1a0e088704c38231c3f8e09270bd385d9c3dce0c17048b830ec12760dbb04fd8581c2d0e1f870b1385c9c18ce0d6705738251c1b8e0a490fe4933e43f1a68b92f7c9ac842e2a0da50bf6820cc173264590f279e1e483f31fd704d9940c2bdf30cc50af2998e4e97242b90f2783224f0f216610bc485b5c3fae1f1704d9993648fb21797251c8feb299f308010f29823c42f3a6279315c82474751a0cd3118f965e467ea16810f588795496f23ae70bf087f141ab26b7929bc915e4bf816b798f099670296f329910bea859d2a6f30b5d0f2982cf475ce1fe906ac82d641afa17b50f96915e62d320d330f1c565e610020b5d05cc83644110274010fea82f842c261e13069682cf42f720b4d0ba6835342cea0c7d0bde857e411b21e24b13cc794c2f1a4421331c822741a5a1715046985f5488f31ea504895e1e63f1a68b920dc981e4e0f30da5331c85c52c0f30c890f2982e6485726639359085c543d4a17ed041999164f372673904728339412ca6db9046285cdcc9b2166eb6dcd1124170a0a6f067782cdc1a224d88bcdcc35742d0615ff06db85dbc1366176126c8506e6191274b9215c98ae4198a15e52e5c823142ebe1edf0b9b9876413661f85326c92562c573091d359050ae6167e09b32084572e6cfb25e390b208d9a2e9731e5306d28f99c67ea17150619978e2d1731e53045c832e448621e3706d28f99c67ea3fad0b8a8234cbc726638b39cc200416ba1e5328ac833142bca61d93b1c830cc18ba66390669978e42ee233f50b5482e6488920c210fe290d642cea0bb914c89f764167a1fbd0666578e6100216810f58948e2ec73))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x391f25b6821ec14f60adb0aed825ec11f60927048b85f1c6c220a49047885e74751a16a9048e8334cc9da2c670548835442d021eb13476593b616ba1613065982ff43e5968ed85ae82cf41aaa3ae6a876c346c16360a730f398216c1ab61f530fc19a7c2aedb0aaf0f56822ba8edb09bf0f56835fab6db16bf0f56825fa96db254104005cdb6175e56ad045785cbcbad97d6d8b1987d4abadb0d2f26b65b5b6e60a1714a6b6c2a2482da09b10444821ec15b6097b052487874c5721fc521e496ab282db5aad37369b33468616e6d84d787ce411720cb91a18878bcbf5a3aa7315c8899c2bb60afb0423925142c4a3fad051987e742c5e1e911b7785aa47d0e1f710fa18f1bc10b632a3053982a7c13366c2cafd6c200415120a4904bd835ec16f61f7b056d87b6c2bb61fdb0f1d832ec10f6164705838276c3c2e08890f8487ac42d020af10fe08288419a21fe13f56966942c7241ad86ac85c52fd5b1def2e169b0b2dd5b1f530fc18788c7e3156ad8fb2834bc115e172f2d56c79dc44dd6aad86ae879dc815a0bdd0bee8270c1b860dd704df829fcc6e2099304cd85e6c14e61773063982eac172a0ab519ab836d2815b614d0f279673411720cb906b285cbc1a5e08af311682b34195e0bad040082a24925a694d056d821ec11121f09047882bc414920b7b0aed8276c69fe1680a496c2c8c3f26099b06cd829cc3ce61e6b052587f2c16d60b8d34a682b6c10f608890b188593411f21f950af4588b6c39209af33e6832bab85b1f5522165b0b63f26179318958788cc85b096311e4510b61aba099b0bcd829cc2ee615eb04f982eac156a09b50bca822843fba0d4105b18fd22cf9b0aaf06cb9f7343f26179304b182d8c3eaa0b952ba88f2cafb9b179b0bb9827cc175620652d7482282cb9b1f55055a5173612820d410682567361aba0d2f306698724f99a0895064a828fc2bbe0bdf0fef82ad44e1a1eab05d587b0c14e61773042d85e6c3f2617930b698af32f99b44cd36e45733673de2eacb666c2a346c2220571f428ab4453fd44cd913787cfc2d7e270d347087b0ca19b1f8334b05833610020a8906ae9a53415b6087b044487c242c6208f105788292416f615db04ed85a042d62654d044a85a542bbe0bdf0b0f82eb4a5c1654da5b8889bc3c3e16bf2d145a5361512097b047d9c9341491614d8fb287e14170a1e4f069785cbc1512404d0aed82dec15f60a493926987248b01724d840082d7411e2179d0f849108410f60adb046387f1c124e1ee70bc6834b43ffa504d0610830d2a09b16a91310911e2809b080104ed829ec11121f0935c69872415e216f10b4085ac4183d6b8d913799582971b0c890b1a9fad4160217010be887f4417121e0f05878223c136677b528c6820dc161a540d2d4685fdaa31b0a890b468917c7d0a20570aed8276c14f6338d1223832ec51ea2e10ad46c5e44197236ad2e4696ad4191a788d3a46823dab91b080f31248e7bc2f25748d854494ec4f1e216f128465e23615124c0d29d89e3c4921a508d8f84821ec18f60a7b0b3d82b6c3db615db05ed8336c2e76097b047d877ec3ff60d07044387f1c124e1ee7048b824ec2c0e16870fc385c9c18ce094706e3933e41491490d840082a2411e20af10524825ec16f60adb0aed821ec164e09db0444822742d020ad30b5885ddc2d860b23068d8364c14e60d63105653036101e62491d7a5503610020a890f2982134f56a5eb5041b83234197236ad26149bbd42bb609db053d8ea9c11121f090524826c43d62097b0fbd85ddc47021681056d87f6c11ee0af10b238785cc2ea080f05bb87d8cb34a69a506c985c542c4a1e23066985b0c14665b60b77ac2a243ca60d3b045d82dec15f608070f0385c1c108e09470f938239c2c2e0b17052498ae4198a15e5293a823dcc2ea0b771f338cfd418660cd305199edd411121f0904d8823c42eee080f0fb18364c3c462186bdbac21ec18f6167b056d87b6c17b60cdb0efd8221c118e1fc7049385e9c3dce0c3b0b438589c18ce0ae706e3933e43f1a5e38b0bac35743ffe0d11069285b0c1a360a730565830ac40be1e05067e87d8c1ac60a6d1637549d63ca61f710f84821ec18f6167b056d87b6c17b60cdb0efd8221c130e1fc7049385e9c3dce16870b138319c1b8e4cf90fc69e8e2ef6b0a890f2987d9411ca3def0fc282e142bb61777047b82dec15f609470b0b8d84448be0a490f06820dc3ee21ea50b8a87f14184a0d770669936243f3a5040bf5ac2ebce9695eb59b088576c13b60a7b04e399ad611127c350f845ead62d1a30f6ad5ac20046c22301d0aed87eec14f60ac704e3822243e12683510f75d2d610020a8905ae8794cefaa36110aed8276c17761fbb053d87d1c158e09c70fd3822243e1217b13e1a950d455a2338d341a88e042d020bb10bb882bc42c420a490f3a831d43ef63091043e87f6c184a0b3d0f0b8334c16fa34310f27828ccdc6a5e358586858dadc6b1faf04d99d654f72a56652aca8b1bce62a0caeb51ac5b0c5b9271e0b91ac327c153e0aad1386508d6123216fcbe1ac20043d6216810b1087d3418e95435b41a8200416ba16810b109f522d06b08010440831045cea0c75051a823c42de2383f1e018eed2efab0801054487834191a168d2302822243e1216310bd890554159a08f1057885bc41492097b05bd82b6c2bb60a0705938276c2d021eb105c0821042d6225751a188227415a61faf06ae826cceeaa7355044a85a543cae0a3f05ef87cdc2c3e1f1f0591953543ea60d6327b8553561912085b0f2d829cc11e60bf306b58346c13161e4d0f618ec14103a1ef53e5087e22eeab0a5f2b829ddc42c4a1fcb056c879cc13062484b9aac793c135e455511b395554125e176327b882c8c3c5d55558fff930a414d9455584979e556195e1e2f16b38dab4164651558fa98358c1b254155854482d743ca67e2534d285e648bca40951b639c254b52a16b11a189ea5415b609bb05438591c2e2a09250b9482e9414920b7b0fbd8576c3fb60c870fd38785c19a6) (ReplayFast.packedGroup 6 0x54438af59910e14e60d1b0fa15e10e2f2a2f45055a5a10e1aba0c730b3987dcc14e61e73047985eac18d61feb34de5de0e1aba0db504da85e54b9057b8386ae936f42d856b8386ae85b0c8a060d1b0b8d829cc1ae6086b0af5836acadfa0db50bca87f728b071eab06d582eac14e60d730bb9857ac10b6171b0bcd85e4cf9061e633b41cf1bc3e85568386ae82ad4d90608d50bd587eac14e61e730af582c6c1b367c83aa6e87f72b9070cd539015b20e1aba0ab50efa8235417061f830fee877ac17d61e7306b9831ac14b64c02a041d5ff42c9e5b033b8193c0ebd327c1cbb81c7bb411da167f05bf82e54cb995b03864487aac13560a730f398322c3f561f890b249afb43dda167f05ca9500aca077e032281cbac418e616730539879cc3d560c6b2901824d418197e03a30187aac14e60c73043587c0419aa0c0ca301c35741b6a09b50bca8d524e40708d51e205480e1b6a7c0332018bac2f8070db5055a8235488054c038fa98267414195403840e857d2c8072a8106395100e1aba2eb1049a87dccb5621df4b801ce37c2d01500386ae87aac13560a730f39857ac3f564718bbfed7a649bd957fd86ae9bbf417061f8324fe829cc1336179332fe87f743bd60beb0f39835cc18d60a5b3eb682832cbfb08d50f31830343ea63ff10635527f61aba086b0af5987f6479e0c0ca0fec2e74174a17e306595bbf6db7a1f42a77ec5e0c3d8576fd9596830aaadfb08d5060659bf6c5fa0a96a37ec7d4c46ce1725351a834142d9a5c3ca97ed3f74111162fdaf4c92e3285fb15db04ed9c3f2b9fb09ed367ed9a7463aa4b9d1cc0553f6100216171fc58576c17421ea119a4523f6beba095cb87ec20042d420da10b40503f62c8a0945060f57df63bfa6f7d8fd18eeb29efb7b3d05245ddf614a65b7d0b2959df614a6537d0b295edf61562595cadbec2d743ca617e304099c272a6fb0b5d0f2982e8c13465d7d859e82f8c19a54d7d85ae87e9c2fce0a530b298204c7681597d8b3887c02d2fb0c890af582fac14e60d730b9585a2c6ce23768b73ec7fa417d20d1d1e7a559f61912218711509f2f42d861f89068d87c6c11220a730bb98352c15960cab0bec827941b8a1e98b23ec28942e29447d9e3782b0af0fb08b70b468777ad0fb0d5d0b8d87d6c1586692105c185df43fb95fbd8644857ac3bd60beb0539879cc1ae6172b068d85b2c2d16174b04f282b0c3f122371044885f62db7b0d5d26dec346c16360a730f39821ac2bd61fab34dec303411aa1fdd05c18de82c37b0c890f9c8b504454260e1068d87e242c660a730438822445a495abd86d18268c3c5e0caf069885eb4172a30c4be5ec2b94735a3670b65ec7fac5eca74bd8479952f63ee62eb0b25ec32241266175b0fad8236c3ce60d730479859cc1516162b042587e2410e20d29068287d043e01473db4c8858daf67b32cd0f2956cf6138e739d045752cf63f7209b8b99ecd51c7d09533d85448794c14920bb12e9ec7dec3fb61e171c465d4f615120b7b0b83829241b4a1e91069c5a4f63bce0817056d87f6c19b6097b0f3d893fabc7b08730f575b8f6191216c50fc482674a479663dbc788d8028c7b0ae106685e8f6f5ba0da51fd65a8f6190e1e870bdc87be2a47b36710438908f61a5217110f80570f61a0a16fd056082dc2e87b1e5305bd87dec2bb61fdb19308785cb251483d86469d172e07b6fdd0444540f612e21f00b01ec3414c2a20c1106a085942dfbb7b41054453f7615123aa7055882922cfbb2d4116e48d02af7bb16b90b1b56f76bd32162f25eec5a94e12a17150f848ae44128d7ddda52e8576c14f617e73d2e5d7763e820c90aaeec794c11f60cfb056d87b6c2c8e0a171c085c776142630eea8eec2b142ef161dd8fd487fc283bb1e533c788e232bdbb0b2306c95bb7614f609c7232e5db76153a09d5061659b76104e1e273e6e5eb7615122d350f295ab7610f60c7b056d87b6c3f8e16273e6ec7e3419995cdd854488c142f3a1f1d0524553761aba1f93055e87d0af1bb0d110fec5637610ee50dd206e83394ef3950dd840482394141140dd986485c2afebb08452b2e57d761512799d0f2953d7616ba7b9d0bed8b97c3fb60c1317ca56d7610020a89116f8e17c5cbe4d5cb1aecbcfc86bb080105448c3bc697e4d5d8aed87c2411120b7b055887ac4b2bb0a490bb885a0292bb0b5d264e90574bee20974a0aec20045cea4c9d0f2a879d4ecbb08350b4055976799232cf1fe451976f73a66b4bd2ec222415623866b52ed32742ca54a5d85448794c16f609a70b0b82574123a0d1d34ce53176f73a745d85448c0d463aa739d044487c242bb60b7b04d38257413921f2905245fe762faa1fd5059e825542d01779d8f728cb1410b63e4914255ee76100209a10bd085a02973b15db39cec7e9c2fce4a9cb1cec2a243ca617a70fd382b6c2bb616a705bd8585c12ba799d8b8e82c74d33b2d610524526763f4e17e730ce54676588e097ab0cec59149539419da64e879d2fd3b0c23042957a762ea616d70f078c414644a3670b34ec200448aa7a9d8f5082e842d016a9d946288392953b0b5d264e8e17c2ca61e7504ba87ff412fa0b3ca64ec8b9416b9749d86ae85e4c3f260b631e425e27616ba1e53060987f8ce13b0b3d0f518334ac13b0d31124550276151e0d85049757c763f5233310b0453c762d1a2d44bb8ec2a246b4e36110aed8276c17760a7b0af3822243e123867280e8200415121e5328309d87411e23e8d0fb887ca41762095d05c087a9c3db61f87270e8234c3fa66ad1058953876564e1e24bb0ec2a243ca60a4904bd835ec15b61edb0b5382a9c12ba1e2d059982172f83b4b8d35f6878346c2215db04ed829ec11121f09240e9a0763e1a6feca40ec2a24803a501d8b8a8a3d44b59401d922383434161a0cb6b7f6c2a242e520a4904bd82b6c1976338d2df6c5c34196d6beda6f687eba97db0c89068d82c6c14e61e73064582e2c4b096ded8b7e87f729bdb09b335569e7b43c9e576d39b65e7b610020a890f2994ec4f1e2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdaf0f9787ebc3cee097705cb85abc129e09ed3cd9989cc8e7a163704b49b3f4128a0d450f1782a3ceb4609211cc08576c13b609c70fd392574195e0d312939cae5418116273aa398ccc4151e1e6906a29a6ccb0e6162eaa39c32242ca21e5105b089752b0e70921199882a3cbd3251b332d983224151217610fc882d84145e1f010fc4962cc168209410fe4834a42d3a5ab3052487b8c155e603d04bd824bc15b60a1324b0596ce14a21e4105505e6cead665eb334d9de374c366333128d9c3504154161b38644893045b421e50af59c26642c5e0ab91cea828baad671637165a8310c19857ab38bf685fd2b5670b7d0b7e8598c86ba30ef0aed9d28a8567098f06278293c2c9e0c8f063b828dc12d2168d2e7e5e2ce2d1a6cfcac59c336c13b617db056d8576c3fb61de70b0b8219c993a2e5f0b2994df4e94567338b1a85cbc3c9e6b32ad99cd4943ca16b33b1998cbfa96673d09068d5ccce10f61f7b2a3158cce9d2617390f9c822e419720ae50b72835943eca34310f3b825dc1a5e0b97059785abc2f5e0daf04a787cbc145e162f04b498d4c12426833277182a3c1a8a0a450f2287ebc125e1e2f38918ca8cc8260ab5263187904afc66ead05ba82bd48d856833a77183574151e5b533ce987ebce2465c13065782e54156a08d50fee857ac17d60a7306b98266c14b61f930bc98588c16461f530f178258c1ac60aaf0497823b4c42579d386ae821cc3bda44d30fee82df411aa6ad3055a82e54195e4c6331ae879042cc65a232f8985dd4c8856ad38f55826ac1b560a730f39835cc18e609cb060d8216c14961fcb0b8d9de4a89a715eb05f5829cc1ae61eab068d8296cc8260ab505ca832bc98c60d410f209bd8c155e42a31c8f9918ab6a70b830bca9318c16826bc3055a58d4edaa60b830bca9af0c1b696d5386ae9de0c3d5609ab06d582eacd4c60a730f39835cc2ee61faf06398322c139615eb060d8216c14961fcb0b8d87c2c10e61fdd05be9c14c2c121e0925d1965f4dd460caf0557878bc2dda09450fe287c0414e2092f0b528c044e3b970538547877b41a8a7793387e8276c2bb659230fa15de4e11aa1f430fc187d4c14661f010af49864c45e6092f2dee85a942c4a1fc51fd69a9443c5e15db057082de41af20a3b0fd385f9c1846163137585864e19c64234a0c9dfd8c2eea1f411b47820329d271e77250982484e52652930bca82ad416824a9386978f952e5270d2f1fa754a4e1a5e572319e08bac42c6e097705cb82cbc2d5e17af06d78253c3e5e0a8f04b490c4cb2267b1326108acb4be270d5d0af58306c3fba08d52631835042df97b13930a8b2d418861ec3068d829cc15964c12a189ccb1410b60c5b052d829cc3ce60d73068d831ac17d67012ac89c7c041aba0b4106a082ad4172a0caf139b87bb43f5e087306a285b0c1a360a730af58306ce4856a138b3185bf294270d2f1fa79de0aa427177506615884eeffa348115e28d802b8271eed3c319dff298270c65220982ad4c8270b4126315104e2f2a38e52631878643c821fd8b809c3574709e1fdd046a82ad419861775263187904adf957e386ae8358c2f26099b05cd829cc1ae60c730435857ac1836171b14c79f18adbc70cbb0b5d82b6c2bb6097b053d94bf2f3c70a270b138789c15b61edb0aed8336c12f60c7b0f2387c9ccb454ee3975885c8418e6167304b987dcc67820a730f39835cc11e61f390f558346c3be60c6b052d87faca4c609350fa187e0c2dea17750fa99a10c101a099d06485038e57220888bfb1c7d0c2eea0c0cb7b1c35743d560d1b34b19758c3fba1deb0bf5879cc2ee608eb04b5836346c820a9d3b415758e3e861f830bba87d4cadfa08e3053585bf41ae6161ab4b1c357418b60a5b0f39835cc18d60beb0fee95bf42eea1f42bb31c32243e860d1b05398322c2f1635e6b531cfd3c3eca7122b931c598c18a55263855a9898e1aba08d53e31c7f74b8c70b830fa15b18e170650cca631c22847b2a1f00aa31c7bb4a5f964638aed829ec96d9786385448d804182e16170f0b82b6c2bb61fdb065d821ec3ef6088904a782ac49fba0a490f7787a442cba1ed0a5d1c2e541b6a1eab05d5829cc2ee60c73064587c2c994575a38b049ba8c3c1165a3840082a243e1208891c6f9edf293470d5d045187c8c3fba1f53054e8238c12656ea38644878c456e176a38f2987dec3fb61e1736518334ab5470da50f4885e742d521f2d0bf19577285471e530b0b9728e711a6ca385199da0a99476f230b045d28e128e1f272c515928e1512084905129b5b2b1471e533d1e8234c174a647d044e5828e2fc60b9d04965fc8e2f8e098d252e5bc8e19121e093b91c24c456e15723865c8cf04644253231fa79448c136a7323846087c02a6471ee519628216c3cb60a73047982fcc3d56098b0f28826d416c23860ac91c7e0c3ea60a333d1e5c48e8b060d5ca891de88cc24739ad1d825048e3dca32c5042d8296c14e60d7305f9825cc64421650bd11cde942ca15a2386ae85e44f04616e519628216c18b60a5b0539879cc1ae60d1b063582facadfa4668bc11d3b0c3cee57c324fe829cc3d560d1b3be187c0419aa0ab50b7a87d0aef8751c306ae55f0e1706179522e1822e4a7866bc386d5835cc2e361f42a9e1c3224156a0cd50f80831cc14e615f30bd582384119209f4a2e1cfd3c93860ab5066a8d9ba938733c117588f6baa38716730fb9879cc11e60c6b0ff5987f29d8756c304bb92b0aad871e850f3b91b0ea5860a8f06a295ff43f5d4ac38f3b9f30ca5876b83057287d94ca057cc386ae9ee0c3eca0a8f34219c30c3d560a730435857acadfa3b8128015c30eef0609212ba187ebc810677fd2b4187bb4172a0caeaba1c32241aba1ded3c219f10c3f064143055a87d5411aa0aaf0fee857ac17d60a7306b985eac2d160a5b0afa9b20c3ea61f8905198207483ba0caea0a1c3574172a0935065787c04181a0d410635829ac3ce60d730ef58586ce4871fdd0b7e82df42cc6635cbe21c3574a8861fdd2b7e9910c10d5) (ReplayFast.packedGroup 6 0x3f87047e829243da21fc90408836742c19699b864483574198a31ad0b8a8861c46ce696111ab8358c3d7a092f0bfa85a943e92162f181485f1411220c5933ee58a6e121a65ab2f70832bce1961e2f04d89038aa9371f6504728339418ca0965330d822bc2d1a1faf04d7834bc4aea7b95042282a3c8e963481317e8576c596a261504d39c32c12ba090d0bf68327418863483068d82c6c14e61e730b2582b2c3f56081b06ad9846c1926162323b05846e1aba0bd32aa585d7410aa0bbd3c75821642fe9661b8b89822bc1912168d367e8c754cd3a601b25859ce741a5e2cb5130a82abc2bb670cb0bf68310c121a3483105285a2412621f6125f65806e2d1a7373334e8363c3d1e42b318ea9ce7496163f150aed85e3c134e095d064e82434fbe6366906ea87c442c196deb8f94858b42be175eb8b1a82ebcc9d565eb85469562a8bd70a890b8a8fd341492179d0b545c7ae16ba0a1338ee8314c14a615fd37e885cb417721fa30bc659bae2f821680a375c2a34ac1638f2ad75c284ce8d671dca575c590c1a66635ca975c2a242d760b7b04a39d4f414921e9106d2906b419a164eb84d7943aa89d71de90b2c5e3ae18ca0b8506ec8a4143e3170eb86328e392a1d7756b197f583ae2ec60d631e595fdae2e5608ab0539835cc18e60c8b0b859d68a8ed708f10b545edae19761ebb056d82f6c182e0d4731b5dc42c2e29436b85448276c696a15db04248c532ead70d972495555ae15121ded2f4c8815c7d0a2b813b8e8576c2e5209db28ce82922fcd708450547579ae69027b94b735c2a242d4e0da7056d82f6c12f61ebb2d35d5f2c14916a6b85ae8350c3fc60cb30b4285ff412857c6b99e08bac2b8d708010fe08a24298d70d450b845d1ae18a60c9937be591ae16ba4d7d0bf1907f43dfa30eea435c2d74173a17e304968294c2bfa30eeafd5dc3f449fd6fab9ed385ffa9f571de7056d8336ce1fa4a8aa3d5c35742f0609591b24826f4463173ab920282742a7570d0d1fa79270a875770fd0bd79582abb571f930bc99d2742c46642caad5d2ccc198565ab84869592a8b57080105448794c19b6097b047d8305c9d56168105248334c3de23a20a755c20044f0e0a88ab55c222c486a749ca355c7e6c4c617aab84f28271453c16aab867e87c6295570c8904a08790416820c09049887e242d3a160ca655c79c4895574ab8f728d9c4644a3482a255c32248e5632c51a418346c2e360a7306b98322c2e160c090498834c4672a1f8906a08fa7a8e570c89042d8316c14b61e5b0539879cc1ae608f30685828ac1b96098b0604824c41a6233950fc4826e41a823cd4a495c5c34c665712b84a2859143c5e609d04975f8ae3ff60d073fa55b8ae10020a8905ae8c75448aa4a5d18e285a0417920ad10610831d43cea502b043e85e9c5b8a0b54a615c346c2e360a7306b98322c2e16594aac15c2434b999682b8aed9c32a90571691140e87b42a05709ed20ce580ae11060874a015c57ac17d60a7306b98342c2d1622c8abe5c278415a167cb86448230cbd3a0d1b0b8d829cc1ae60c73064585c2ce3957dcb864487b94658a085b052d8796c14e60d7304798342c12e6098b38e5c7824ee461608b0e5c2a243ca61f6d195957b2e2d0232810b1d53b2e3d2276f2bb65d65f42c1156cbba659522c3f26296d0f1187d4c6be672cb852d8796c14e60d7304798342c12e6098b3ad15d32e13361f9b1696829cc11e609a906398222c761570cb8657822bc15da4a5ca065de7cc115d7f4b86cc858e2be970c890f1187b143f060bd3050e926028e972f0505475ed2e6ce20d3129398ec2a96971f0d0b1b5cd2e3c8a62fd1b008305c3c2e0adb0fed821ec3ef65c0aaaa5c216c5ba271e0a2a5da52ca7e5794b85579652e6ce26a9cb4a5c78546c023e850f848b11c182d414b85448794c16f60bed11605392e155e0aad2b25cdab4f715664bbc789512c15e208f10b408dd341492097b06bd82b6c3db6087b0bdd8331cd06a0888aa25c794c3e122305043d82e7415b60cd304bd97372a097080105ae825d4ff3a1e74afc5c7e0c430d6f8b840087c2465a20af11c0259e2e3da20c210b405ee2e3f26162304919a582971733310b285ce2e16467d8aa9c5c2a2412ba1f2918ca5f62ed8166a0aaec5c594414222c4113158d9a2ab1716171b009afca8b170bf317e8829cc2bd6262aa4c5c5a2c45422f3113155862e45423b04a0c5c7c047b2a0aa0af45c24442c222a20a745c2d743f4e17e71c2f9327418262ce50b295aa2e3cd20a8ea545c5c746b4d728b852d8796c1ae608f304b98262c99156c8b86a29cdca99170c8906b089752a91715eb05f587fac14e60d7304798342c2d161f733ad15822e3ca2165106b08f752be1722a504575bc2e579a0b92a785d042c3e01770b85ae8794c174609a312125ec2e138e739cad85d35f4d61715db32f952c2e151231d539ce8576c16f609a704ae82e742f3a4f7cba85c3234c73a6bf32b058576c138e400ab485c2a2445661e52b885c794c2f660db306695042e3c121609375185d04625a0c8abb05cdd1c14a5560b84ed89ca42bb60b7b0b0b97d72d4170d1b0b8d829cc1ae6085b05cd94552f8170a452f605702e3c8a703cb605c346c1636171b0f8d829cc3ce60d730bb98322c3f960b9b06558da7c1b25400b840082d7412ea1e75062a82954ecba0b3cb3f9dee74191a09db0aed9afce16f609a70b0b923f2a7e7168d399e9463287e762fd3bfe5f7ce565a086aaef9c2a243ffe0d9d3af9c7f246c0955f38f1483032cbe71e5322f9c585c711979f3bd4e82002b3e709e5170c8b74293e70a1d05e95c7ce14e6091aa8f9c322410b61e5b0539823cc17e6098b33795dbce144a0a48ab79decf46c2166f38b288794412222da0ad79c2acc2d6609b30f3285d9419ca16e50f728cb1410b60c5b052d8596c3cb60a730f39835cc2ee608f30b7982fcc1a1608cb068d87e2c2d960a2b050d87a6c12e61f4b04c5822bc2e5e6372a5b9c79a4e6e72455262e54dce1a220c0cb1b9c2cbc2f5e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3330a233c7d84cd4e0ac8ac33c349413ca09c506e2986f4acf960679a1883224cf4e0bd10be882e243c1e0b0f2c6e59e9eb74e0baf22d35ee9e19821f18add3c35741506175306db8213c19861fa9068d8226c14e608f306398322c18165472a2d3dba9c11ca0ce50697858dce34f33c12f53829cc17e639ad2a3957a9e19165146b753d4a9c2e6e0a3729d591cf2cd4f0c890b4482d241a92174923d58d624787152a7aa5387a3c67826ca70f729848ad94f51f322538cb146f4954a78fd4834bc814d44a78b28858443e0158a78b8d8226c1ae608f30b858302c964d40a786449851c14e60c8b042d8cb142d86089b16b4823cc3f120c0b131252c9ed24e1608b993c32242e8a2634b193c2a243f8a171506d285a94149217b906d8827e2ca4f094f06979249af24f1fa70bf39a972d24f29590b285249e3cee47c70fb28239419ca5a2705475789e128e09a704ae82a243ca656f31b08822cc49995a278422836142f0a402705d787cbc2c6e1faf04d782a24a7561e2f0457824bc9d1615db04869341ce60e162f1b0885f24a70d40278b1b8ccc418e60a73068d8c414175e1f0d19e051f1e175e09af25e382a3ad78f3b052a3952f1ebb8e1637065c8ccc4121a33c0bee3c26ccac955dc79a189551c2c6e1fa93ce396e549e0e56c6bce3c57ac17d61feb2015829cc1ae608f305f98342c2d161f730b0496b1c3e0156c7bba387c04e58e3d710fd756b1e19121fb122a387e22e58f1e090b0487ec414e21faf2b6595d1cf18e0a7305f98282c8a8e1f30bc63c322419160b2b0fc482d248a8e1ff30405835cc2ee60b9b06558bf32ee8f22750fd755d1e1aba6b4704458b5c411e646aab5a3c32241aba1e090b04824c43f621f890645829cc4f922a710fee5551e2c6e1fa934a35151e19120d4914ac82142d28f67070f9793c1cf48d51479bd2951cac28f0c8905f98342c3ca216510f04858241a92174105148a882f48f162f05869911c658a085b3683829cc3c5e0bf329c3879442ca21fc53945828bac88f404719e093c2c1a16170b0539835cc19161ff32a395011e3c5e53870fe282094145e36110aed87e9c2fce6b8719b3822bad70f385f264e9f21c2ca55387840082d74ad0e673304578b95463aa171505d295bcc2bb61f470fd385f9cb67a385f264e8594c2f461fa3059e87ff410ea0d8105aa55a1e2e3a22acb343c5e8c1b465d7cbd43c322413ca3c810b6287d4c3f121e9d325e50a1e10865a20be43c2d74c10e50870f1793a2c2f461fa3059e832bc16fa08133ee593bf46fc95087b6838db02c10f0d1b044d829cc11e60c0b304553c1e161a0d1117e885942ce0f4d07398351c1e10020b5d0f4a8265418ea1ddeb983c58bc96960ab905178310c2ec25b32b683dcb2c10b54d07a5a588a845fa261b2b283c5e44ebd6094f2c83c79dcd20f0baf0f979301ae20f0a890fd0831d4668a16c70f638271c1b8e0a150f5c82b6c3db615db05ed825ec182e093b0b5d8269c2cf6095d04448272463894c07a85d87a14142a1fe5045785a34d97609af06979efeae00f08010f298e01c9056095d0b40824743caa3c0506698b9d4173a0a34bdfdd2bec8e96245f0aed8276c618e5dfb054782914125d5dfb8547879143c5e717b195187ce411720a6506b2858bc145e38071f1682574503a17ed064e832bcdd5a0b2306b1824cc3f2636d105ad56bee3f061ec53f1052beefaf609213cf98276c603a15db05579c32c985617ed1a41822e415ca0a6506b28879481f61faf2b65888d4617940fb84a29c4ac3c5e0d0b0585834c414e61e73042d82d6c14961fcb05b59268c11f2094d042a857a2faf7245f0aed8276c3e8e09c70fd385f9cd6b6627b3b3d87ebc9cf6717b9a41824346d5a0d1b123387e4c14e660eaa73dcea2c6179767b8b229327492ba092f2825832bc155e34833a55932ac9855627b8f9c822e415ca5dbb0fd7858bc2c8a094528159327492ba38070497878bc2eaa09752825832bc12ba0d9505579c4ac1a6217ed064e879c41a160b0b0539879cc3ed60b6b0416825342cc67e9caeddc200459e616e92f5d85a042c8233952b658c2f4446a0b5d0b1782abc9056504b0fea97522bd770b5d0f298350c2c5e0a2f1f1682b8415761edb0b038359c15b2083314ba859f414857cbb84ae972ee123a3b84b65dc26bc1a5e68bb122f8576c13b609c735ad954ead17740cb2b05954eae1771e712395542eea936673b0b9c87ce4115e6f3b8b46858bcdfb65ddb3cf959ceebfb61713259d822bcd677168d334e52ceeca760d2f04d79f4ec115d433b86ba954eafa77168d18ea9ce742bb6558b2a9dc2434b5e5653b8486834bcf876663b115085b0c2e360d730b85822bc8e7a0a8f18ea92c2ce73a794b3415598ee115e168d18ea9ce742bb609a704ae832746cd27df3301d5f0ee3be2601b04575b0eef16608aea61dc2a24723e4b6d043d82b6c12f608fb0524836943d22179d23b5580ee3c820b410b065ff6e10862e6eafeddf76c115d6fdb8b6c8c01a9fb71fff14028ce543c820d4105a08dc043fb2160d0f9283672a7b71ed310c388d5c6c917ddb8b469976abbb709db0aed95bcc6c220ba511665976efeb609210fd09e7cc19b616db04ed89ca4603a0adb0f6d8576c2c8e0aa7252e9ab6cb9b61faf0657826cccb556adb86ae82a0c2ea615ff043f8213c136667caae6dc3224168a08c50f6f8597c1366090d1b5687e4c2f260b631783859bc5c6a64a31b085fd6e1a5e675aafadc216cfada554aa7add29742bb609db376e59d6e3f5e09af04d99756c72156b5b84009ceac2e3a1ff50b708ab44cf160c74aeadd8a6c151e090d3ef98dab4690665ab2c159d2ac735a5ee1363185e4c1a360b1b0f8d82abc3c5e0a730f3985dcc2c960acb0f758216c17160ccb069587eac2dd60cab23cd8b2d44c2a2805382d8c6b4138a236718148c8a411220d411ae25c16e191209e51b2487c943ea61f89051187b4c3ec227011ac482b228f370a8906ae87ffc9e3a699b04f2824947d5a171516228f2cc104a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9eab8a7c2a243ca634310b17828bc700e54fd21b58d8047c5a095d065d8a07415b60caf04bd82ab445660aaeb127db3dc121a0d2f064482ebc3cee09af1b568cf04735a558f3f7b82a3c3f5a3671217b8d20c2c6e2615068d82c6c596a0a730f399379c188658670b258352c1596085b05c58332c2dd60d5b2d87982dc112278b71aca5563e1aba1fff39fb836b43f5a36710557832bc603a650f1b008305c3c2e0adb0fed832ec3ef642f71a419f7ccc2ae1637068d82c6c3e361ed10539879cc2ee608110b258352c15961eeb0af58216c17160ccb0b758356c195664b72d8787a648e6e340b267382f646de2095306ce952dc3fb95b0f864483574188660b706c99e2dcf5561fd90fc4959f419fa099d3dd39d98aca1f1e5338658576c158e09c7217b8d20c2c6e0d1b058d87c6c45362d452beb829cc3ce617730b178592c1a960acb04e58216c17160ccb0fe585bac1ab60cab325b824bcefee30bd0f178247419a60a3304d28861c2e2a1f83066287f1413ca0a2f305b9e2daefef7d370f4c91cdc11261e2330708861c2d8a2c30b9fbc2a3ca3ee62fd052287914125e1e2f2afb82134b06d55f7865797b741ac617633caa87fb43d8a50ed1a41547deb7ae6bd72725832bafdef0a89068a82854e3ce4f5b06579392cf1e247d72a2585b1c15e208f1056d8dd34698142f79bd28cf0466624196b67bc78342d1a693720db834bc135e0baf0f3b832246b2e36ad26db898547c6a526126148d20cfbe622a10f1b8346c1636356526f3829cc3ce6178b0b2582b2c1836085b05c58292c19961fab0b758356cf4ee1fad3e5e982dc1b2678b704f283714138a21870fc48798c2c6608911914834a419821fd8bd3bc3224972e7c7723db8349413ca17d904e29f602f8ef1fff383b8364cf16e09e506e287e64beb6218714428215412c60a6cb83bc7ffc1126573704f2822943db21f531e5985bf42c4609d5053651ede1aba4737044995cdc5e0e3f2d04f2879642eba1de9045287d84e8514db7bd4b8ccc469066f97068d82c6c14e61e7306458352c19963b05290b506de175e4eb70ba98783cad6d4eb78f3b834bccd6d56b784d799ade6b2e36ad255b858dc66627a96a55bd1cf469060d1b05398322c760a75370547829143c8a4536aa5bc2bf42c1964b786929619c55e578b78644821943e4a08a50fc4927cc3ea560b786448224ca7b6573704f287c9488ce1f88ab9bc274c138a60e0a39bc32241b265337043287c94114a4c66a99bc3574520a6aab06ec5f4de18860ac51b248ee2460157537b8cb8ccc4c5fa0a8ea29bc78bc125e738b2c1b5a4de3c2a0d151b008305c2c2e1e17056d8576c3fb6087b04ed87dec135e0d2f05d78d65c6d5a1e771a4191cf4e32e333105479cd2cf81654633c789392ce46a5837048f5e0de3fda2a30ac1bc7ffc9852348305368346c3ec60a7306c98216c3c461f530b9296b42afaf16b92a7e9c01a8faf0801332582a22b7af1e15331e5af5e3c2a3601060b8585c3c2e0adb0aed87f6ce6656dd7b42b82acc3c2a0d151b00821cc182e16170f0b82b6c2bb61fdb065d821ec2d8e0a6704ed87dec121a66d6ab6bc5b247a8d66d785d7879dc135e4cd70f9c832e43e5e42d73275822ba85af163504a79855cf3e63430a66bd795c1a5e78d73af59e1f4edcd78d784a79835ce1ae79f30b1b5c35ec9d640cb065b5835e96ae1df13c789702ca8c667573af59ad5cc4ad67578fdb834dc156e1f8527255ad5e2d1a454aa5abc2a3c3f5e0845113a9355c5d627f5d1c575b55e3dfa1e42a6abcdab4d8c617930f618e7bc1a360a730565821ac3dd64fdb30abd1cf42c6e3f8d0b175795e1a5e7197049087cbcc8ce094f05479e3c4bd8254630fd7832bcf72a4e4ab12bc273c1b1e0bbf3c7897b04b8165463044f8787c3e7e098527255615e67823220b42bd941ca9ce1df105d7978d43e5e094f27cb57e5e10ca4266b7cbd862ceccd4f9784d78d0c4d82e1e77364b96e5af72f0adb0f1d56e5e1a5e71970b1b52e5e19120d5d0b3282d943e021f110fec878642d821fdd0b06830a43f1209490fb085fd41b7a3c38b8cbdba5c6f4a612320cbc59442c222d96af4bc31cc3e016e978f728cb146782085b053982fcc894d7a9799e09725c3dca32c5042d8796c14e608f305f99b79ab92f612338d35b25e12420d2f3c4b9105c618e09b31b565e25ea12e1636ac4bc35048315689785399225e189617cb1a065425e86760c8905448d20c1a360b1b044d829cc3ce608f306458352c19960c0b1d829d99ca42e4f032f4c822bcf42e1f890fe48292412f60d7b05bd87dec15b61edb0aed87f6c8316087b0bdd87e9cf24e385f0f0b859043e125b7d3c4e857c2f42f0b6105289a85e3c82418aa50bc3224f82e64d8a90bc322485ce5eb33e0bd3624138a27c4b60bc58dca02e0b210f3b92a4ac82f0d2f19e05105e142a1e451863834bc3c5e09b32ee45405e3cee0d2f2df387b94658a085b052d829cc1ae6097305f987aacbbcd5be79bd28d65ca7ce3b053ef354f9e19160a730f558f6bafbcf3f4f2ef3dd39c13696de784c5951ca9bcf0cab0bb987c6c2d8565e7a7819c69cecce42e7326c8af6c690571e785448336c632a2729056d87ca4e1e16ee7865287a741a5176e7840082d741a861e9504ca830f42c7a602b0eef5cb9e3ee21ea50f8258b9ef73a08aea173c28bc1572162eae73c7ebcbcd62574a673c7c942fb174e7b99185942a9cf6d670f4282ebc68625e3530735a39e6d3e50e6a473cf204f50e50e7857187d4ac1cf0d5d2db382a0c3c1e0db704278330c92ce1fa9068d8f424b14d5b678697879dcc6ce1636b9b3dd42c191a7d66b1b3c2a3c3f525d66beb3d8e7499395d67b2339029adacf65270f069819c3cee496706979a59af2cf0aef068885f62d2cf0baf2f335259e1aba0a8306db8213c197255ab19985799e2c6e0cb9323382a3aeccf0c8911508bf441a224d89052882d843f12418b0f92835047e8d4267864482794164a17252633c7e243ea60a1d2ef25919e6782) (ReplayFast.packedGroup 6 0xa830b418783c19860d1b058d85c6c14e61e7306b9831cc10d61fab0575859b43eaa0c0d040887c042fda1f1105fa8e8547cdd6e7f84d7969fc78620d2f05d7919fe3cee6def0b1b569fe78620baf3f77529feed7e6fbf213f8f0c4a8fd427fb87e98efc2db609db180e82e74d37d547f8f27826bc175e0d2f0f3b97efad0ff0801053d85c241b8216f12ecf826044c015fbfaf97858dadf7f087306a2878743ca64dbf31df92efc711a0d433aef52efe15121e530bce90e7ac77f1e53387e8276c2bb645f2b6dfda3bc19a54dbf8bf182e74837e70fd0b6d8276c603a69bf8f6d8576c16a20cfb1310950fa837f46df069385f9cdd7f486b05a68314aed7f1e4f315f878541a8a413f205f8f0c4dbae7eef24f79167ac57f68bf0baf8337ce97e1edf24f79967ae97f0a890f298350c10e61e1d30cf928fad17f09af2f1f902fc10e61e1d2f9f502fe17fe59ef32cf57cfe15121e5306a1928fcae7f70fd06d085a8419b616db04ed8776c2fb60adb0f6d8576c17b61fdb043d8289c3bce0cfb068b82dec2c2e4a5d06138219c16a208d10fc69a27a827f15ff34f79967abc7f563f043982ecc3f66521eab1fc2a243ca60d430f0e9867c8b3e4a3fafaf91f7ca73e08d32a1f8576c887e0ab105249337c12f5543f854482dec6c09443f840087eec14f608270f1385f9c2e121f8d06e09197cd63e5d9f1112826941b026a5eb3efc34747ef147df840082a243ca60d433b6f824241b8217292ecf83604abbe091d06699d77e99be0c16aaefc350c99be0b5d0fe385e9c182e09170fc69697c2bb61e270bf399b74d63e537d1d125db7ef5be4c6b053d91b7e2bb65a5ebd6fc20041a861eb104d89767c178209c1226f85e942d5208fb266fc2b6c178e16a704c68257289bf65f30aed8321c170e15e70bf382ee4e5ce08cd3fafdab44538d5f5f840082a24aabe0aa90f949697c2bb60a7b064382e1c2bce17e70b8487ac413625d9f05dc82f043e0a08cd14d35557e16ba1e532e2f822cc16665a5f0aed87eec14f617e718778294c18a61dfd0fd18eeb48cbe08cd0b845197e10020dc10af85697e1a867f22b52fc2d743f7617e7336e8c3bc2be25f7d05295717e10021e532bcf9be7c98d60dc12ecf9367c13460cd3050b8785c3db61fdb0bdd87decfc3e15f0b7cfc29ec2bb60c5d252e55e7e15120ab10f58826c41492097b056d826eca679539f85448794c873f0d1d2e9e82922bb3f08012f65821829b3f080106c09ac2ccdb9659f86819b75a8b3f719f068198ccc8bde551f3af75c67e111e551f0fdb5867ee1fa0da10b508336c2db609db0eed85f6c15b61edb0aed82f6c3fb6087b05138779c19f60d1705bd8585c94ba0c27043382d4411a21f8d344f8f0c4fddd689f854482d743ca6531f04849ac7c167a6ad13f0f82474a6fa60d106698317414a6172914c85ac7e16ba0ba331e483332a63f0a89263582ac414925d1f848e83174aa4215e50b545547ebe5e22a50af582fac3fd60a7306b9823cc17e6168b0fb99c87afc3f70ef05445787e3cca32c5042d8316c2cb60a730f3985dcc1a3616cb0fa588882e43f322135e35487ea83e6bd70faf82b7c3cbe09df068187ab4ead5541f849082cbc3ca60cd30b0b8576c13b670fd15989b75c93de75ef22f7967bcd3de7196bbf7c8a94afdf15eb05f587fac14e60d73047982fcc2d161f731d828c884fbdf16510b088b102dbdf33c119109c65aebdf2cf50fdb557be155e1ead0fd7517be101e1ead0447567be8eda0bfeb4f7d6db42bfd49ef8f6f87ab42cbd51ef842f9c65c196d41ef930f82a22fddf0a890f299d7aca1de0daf0fd782a3c129e1ead05d69c3f4155e0caf0b6d8276c603a1edb0aed82d4419f60b7b0b0b9a3bc19a60b9d13108d812d1df1e530469997cae1df1f711b02543be129e0daf0f3b87ebc151e0d2f04d987ab4175a0d0d19e09dbf4155e0caf22b790fcc723e4b6d043d829ec15b615db252e85d44123a0d1d118f515be3d0a1e450522878bc125e34833ef98e6b41a360b1b0f8d829cc3ce617730f05857ac1836085b05ad8356c19566eaf2937c59942e4a5f4b0fa95f1be10da64eaae37c2dec134e161730e55d1be15120c530ef385f9c15b615db04bd8305c134e0a4930e58347418fd7faf9c8f92db2bf5f1fad3ee35bebe10020a890b1085a043f0209d10f5d82f6c1b4e6deb04ae5cebe15120cdb04ed82b6c2bb60cbb05bd87b44adae09d0aad7c336c4d42538aa2d7c2a24102e51211ad35a6be10020a890fe085dc4b4d561af840082a2419b6097b2cae5babe19121e450522822bc3c5e092f3e5787e0c3d8a3c810f1182f4c143a68af0fc45f2be1aba1f5335058358c1a4669210fee8a44c8df978af8fc19e0dab15f370516f55a2be19120c2904148bd142c1960af85ae8350cdaad7f2f9bd29065abe5f58573d4b5bcbe3fd20a40a797c200413b60a7b2a3187c2411120d7b0fbd87ac43db61fdb0b4082c1c3c2e792eae97c21ccb7ae6bd730e45d4be95521f553aee830328a5f6add04445e4beb34a284cac97c2a2416f609470f939c1e41491612f84ed87eec14f61f093d4a8fa3469ca0adb0af8878ec197616913517c7f8419a14a2f8b5296baae45f0c231930548be16ba1fa30fe28c98418fa6a3cb617c58d4ba9e0baf2417550be1a36089b0539823cc19160c0b2278520be135e0d2f0fff9873c2f220cb91a8887ebce6ce1e7725a58cf04735a5c971d828ccc4618e0a8f26db8d20c98527667068d825b43cda162f053982134159a0d4b20e7826642bb64a173a51828bac39f351130675073e10020b5d04ed829ec3e8e0ac704e387e9cf24e385f044487c24993a5ccf0b40858842cea097d05aa5733e10020b5d0440831042cea1ffd051a5133e1376087b2e058222471be0bb0b867c203c2d5a17f6b067d1cf43f5e6c8b054796d3c2bb60b7b04d38585ce19661cb3ea756d3e13b609c70fd39327492ba504b21a7c32bcfa9f16ad05575753e2e26624f0b9c87ce411720cb937b89c53af29f1f532ef98316c3ce6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5b052d879cc1ae60a1b05f5a1683ab433483068d829cc2bd60c1b42d0c7c041aba0cd50f5a85e543fba0b7d048c9a84c61ddf1a18b128e9d42e2a6a910668786863d720ad8d0d0c794cf1e20cd2c0d0c5bc4e3d5fea1ae379befdad4216f10aed8321c170e0827069385f9ce3d5d6a18f29971bc603a15db05dd829ec190e1e8704138349c3f4e16e70bf385ee42f1a486b7c50b32847e9a82a13ba885a9b05430a8904ae87c7413921709343f878b48b91cca185448794dbe420a493bbe8334c12f60adb0b53830cd9141f8a1840085e7411e24c6b069687a04cdd5c8a1840082d743ca6095d0be98c98418a60c7d0f1687be498d61e8105d877c8615120c170f0b82b6c3fb616a70fbd8c3e36e43088d6d209d5c32e4371e704d7a6c841a5e257539a583454121a65e6cd90c58dca9362575068a9cd2b16435d4f36eb7cc862f4e1fa7043382b6c2bb61fdb065d82dec2fb63f8cde90c25a4603a79f2ce90d65f4be39ed219160ab48612f60b7b0fbd82b6c2bb61fdb0ef387e9c3c2e777ce290c33ac15d60a735c90c35cc18e61ff322537a487e2425c6ed490cc074b8de79f37890c576c138e1fa7264e9412bc2434a5d0aed8276c138e1fa73cf992573bc436c2f36eb6788618e61f730539823cc13361feb3a4e6d8861a067c6eeb10c7d044ea9962185d7b6883cc430b5d05ce85f8c196616431da08214bb443fc2119628296c1ae60beb11529c65be443fec106018294c3bce17e7056d8576c12f6c020fe10f0b0485edbc21848a825742fda0c9d6a106b087af8233310639829cc1a36a540ea10c22bc12ea1e7506ca85d55904242e7062185d85af8217f532018ccc390430d110b06821ac18d60a730f3982fcc2ce64b8ae010f0f05af82e7c12173a4f0417e60c0b0539823cc1a96089b0f4ca3503af830c43304382b0bcf830b2f06d785abc145e22c128f9a4f0417e60c0b0539823cc1a96089b0f4ca3505d38193c18f288594416c25e8ae1e0cccc418e6167304b9829cc3ce60d7305f98346c2d96168b0ba58296d4a821e9978e082cbc1b5e16af051788b051382e9c18b17aa706b2460ac2e4e0c2e94f5b989c1c8e083223e3831e99064490b9d23830d1126738b68456ddc1c1ef60898adfd8333c119989c69bbd8315eb05f587fac14e60d73047982fcc2d161f73656065b063cca176506728cb1456aa0a5b0f2d835cc11e6097304c5b2b0666625472c560c2b2c2d960a730f3982fcc2ce63331225370b07ec8222a4c160c310c2ec2bcc1cba0829cc2bd6262b1a92add039983087322d78314be9831ffb04038301c15b615db05ed821ec2c8e0b2704ed85deccb4644cef460c2004140e1607048382b6c3db60bdb066d825ec18f61e4704539c00bfe830aad62a06fd063f120d63281ebbd068b9a2755068273d06188617616aa0add0614a26a170f2865d061a360ac2f3a0c344414a2165105b09062c1a820b417ea0829cc2e560d1b0561823d43f06351f2cf9859ac10ca08f30f659e373fa830c8906458352c15961f890f4c9339b9a8358971780635061a22340b0fc182b0baa830c0b04798226c1585a541862182b0b8a830b234ca061506153a0932fca0c2a2410d20a6905246650667566f0af4a0c3574197a08bd047c62506100209750f3a8310466dd9141a6f382793c2830a8925ee87dc419e216250524bba0416f615db2ad06b906175ece41bbf79b7bb1c83383506577d9062bd60beb0539835cc17e6168b1d829f7bb0c8378f129d89a4f4eef9da4184268365c165e0daf253f9af5d7c02af8106018340c12061603065a85cd4618e9041710082ebc3c9e1e7704d79febc3e1208892f8582abc2f620ab10f58877ac2fd661af0f3985dcc15b608eb04b58779c1b1a0a530b3187f3320830d5d05ff857fc111e082f2d3f87f743f6e1feb12208c8835f03d78104d782ebc3c9e5a7f7b0075e062e260d453eee9b78c135e1e4f36eb82cd4175ef6010bc882a343cee0d5d069793bfc67820aaf4b408339418ca09650b619f7cc1a360b1b0b8d829cc3ce60d730af58216c1ab61ef358c098d7446de0b7d0f1787f74170689810fa982a74c07626e2c4c0c5c8c2fda0bd2d8c0c2d741a8616632d6887d4c15a6ee810497826143c5e09b178807ba063fc60c1311129dc2cd4a21eb106aa914bb2d038f010f84822242f620ab10f58826c4c35e1e2f056d8779de9021e6519628216c18b60a730f3985bcc145649610b3182474119a6ad13528822843fc645cd04977d2062d860d1b058d85c6c14e61e7306b9879ac3ed615eb060d8216c1ab61ef306c6b82043ea60a9d06168598c92c1e08186ae87e0c3d8a49610b3194ac4143a0bd3045085c8c1a826decc780c794c10f60c7b0f3d82b6c3db61fdb060b8589c102ecc01130a8b2d46aca22a106218330c1a360b1b0f8d829cc3ce617730565821ac10b60b5b0fd58356c195632c525cbae404430e0ad306e28334c13ca0d253c5b824bc18462b84dc80c794c146608a5054e8334c126609a339317c4063f460889356e859edc402087d05ed827f43cce0c82df00c793cdcfe171306a29f774dbc686016b007d806135e0d2f233f75806135e0d2f05d7879dcaa3e1636c300c5e44151a9c010601b88043e120889055887ac4c35e0adb0ef3823342ca5e201843d879ec15b61fdb0bd38305c102e677cce00db75cb6fe0baf460073006bd326afec600c34bc9dfe1e7706ae82abc3eaa33c11fa787ad42f2a1f0121ff8cb142d860d1b0539879ac3ed615eb060d836343fba0b7d31ae8598c2dfa1e190660824644c2a76dd049797a64f3c61f530ff19abfc15a608890f589a94287ff0d5d042d8316c14b60a730f39835cc1a361df306358286c17d61fdd05be98d74198616630bba85bf43c32752ea77fc7ffc159a166d0675829cc10b632c526145abfe1512087b063d879ec15b61edb0fed825ec3f8e17a7060b8245c12760817052487e34751a62b92fbf87ac4c35e4eab19e69a8babeff0b5d0f299ac7ccfb20b3d066982f8c18ba2a24adbfc35743ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc08dd18d919ce32dda3185bd8251c2c2ef94131b5728c6182e16170f0b82b6c2bb61fdb043d8276c3ef670fd297e7f0c676de4c9cde18c7c343f52fec0ce18c36b466625f1d20159151c5ec9f4318fd6898ac3fd608f30fb98ccc4f38dc431866d885bc3e1208892ad783454e75de83184b4858db50630a8f0f34ac0c4129e8b20d818c2484b92dd031bdcea2c8320630b0d217b780c62bda0a8ed018c35043e31c03184b1822950a81ffd185b28ec1419161e8b053985dcc11961f4b1c457df461a22542f056175f4618020aa113d079f4615c21ef10b4071f4610020a890b58832c46711dbd186819b75c10da0bad3f7782adb17a308d53fb89484c3d69d3d18b89879ddc7a39d110aed85aec16f60afb04238251c3e4e08e70b0b82c5d03221de705f38205c15b61edb0fed8336c3bf6088704c38231c124e17a70b43879edf6a20c0304bbb0743a3a30d5d0fee82c0ce3e615eae0e8c365c165e0baf0697a3d44151a5fab04578580c135e172f054788a942bd61deb05f587fac14e61e7306b9823cc1a161eab068d8792c14560c6b04f587a6c2d160a5b0fb98d9c4658a2eb1506885ce43e7208b9053287d942c5e0a2f2c51b794416a2e0d10f179d68c1a6a7a3d051982e943dc65df32a1f917ac2c1a09f10bd8b58841a0a092ef068c7e8cc64da0d1856187e0c3ea60a332d85bc144195e0b9517a285ad39ea3a541165a63d466862f7518457add461aba09030b01858dc135e172f2bf787f73f6a30d970597bd94564a217390f9c822e415ca16e50fb28d0c4bf5609af045782ebc1a5e67330b17828bc151ef0516f288248416a20c892a1f997cc123a1fc92a909747c3f8a17b10f17b4544d946085b0f2d829cc11e60d0b04c5af943a2a30c89068d85c6c14e60d73064585c2d7ca3a5910fc477946d216543f048e834743d22463d22d57d94610020a890418830c4146215f7068787c3c17ee1709063b9d5ac2f5a1ff7062e997cc2fc60b2cd928c2ebc2e5e6dd74e28826bc115e0d2f7b0097eacf8d60a8ece28c26bc1a5e8c517b00947bb18a317912fd5822bd10a20a8f0bd683614195e092f32f982e74134a543f04f89a9ac3d2216a8c428f4145e0a30caf0bd682a3ba0a3e05132f96414610e22ac0f028c200416ba1e5305198234c2fc60b9d2a1f834743f9217a522d5832cc110233c11fa787c04151e0cd53a5587ad42f2ae9913dee8590c3d225521059eb8c442d520ba3191885d342f6209f10bdc85a642bf27e2b0f17b164419860d1b0b8d829cc1ae60c8b0b858ab054b231e310ff8716463f0659230bba9e53c18b6354104067a6461aba0d430b178250c3e220b7d0fee9787cbf1615eb1f1782fab03230d9704bb834bc115e0b2f6048b2c44135e172f05d7832bcdbae17ad0547baa442e721f39045c858bc145ef7113d1e7aa4616baf60105468cf047e9e8711049094ec50c82d4910fde96df5b6221efd5a488794c19a6089d05ce832cc17ca5e98da48c5f4c3ca5d49185448794cd5a20c530bf18334c3e3a0a490bce823c43e12087b056d8231c3f8e09270bc6834b4186a16410f8070246cbe60b5d0bf182e7414a60c532a1f87ef42f4a29916d887dc4616ba17e320fe8294c18a61efd0fdeb6c430e231df16d20bee84195ddb1185ae8350c167a36f3064172c463ca60c0305298594c2fc617d3066978c46100217e305ce824b4165a1621061a77447dac21feace88c276c14f615fb0bfd8321c170e0827069387e9c2dce17e757b085ce43e7208b90572835943eca172f04bba244610020d971a18822bc175e0d2f0597828bc151aca1105479c3f411121f09432092db415e2383f060185e342d02e8c104bd97a6490d60ae1056dbd30543420cbb0b23bc68394230b5d1a18826bc165e162f051782a35202209211758831cc3ee60a73047985f2c19361feb11529b75c2f5a17f10657935f4945e522f0f17b3f8590228fe10b74831f4e45e08f8e408c2b4c134632610b9e8328c912d9011d8709b75c2f5a0caf26be928bca45e96e144f0824751fc2cfe18bf19bafb1fc30801054482d743ca60cd3060b8285c3c2e0adb0f6d87f6c19760a0705e38259c19f60b070fb387decc15e8de1059e8e285d3c250f1057083544149216810bce83694509a16a8c6f0c2a2416ba0d43041e857f43bfa0a4374f0943c41aa20a49059c85ca4b545e9e1854482b649d960cd0c4f0c2a2416ba1e53063e8c98414325abd0570b5b8419a60c170f0b82b6c3fb60cbb0fbd833443d226e7d052475b86169a486acb70c200416ba0b510fa8b6b8413020c7d050c76b8616baace1041e9ab443bfa1efd2d5eb0b84c8d60ba50b8b8f0341671c2e18f298350c19a60c17527082b6c12ce0a42d670c2d743ca60b3d18778e2842fc688e11c46a9386182e0a17056d87b6c140e0b070fb382b64c15e15e5059c6238610020bc10b4c6c38616ba0c031152935f414a6165306578204c2f5a0b3d2a4585e8c3c5daf6185aeb798418064d7d05298594c10260a13059e85e8c2e5e0baf04d7820041512cd610418830c4192e16f705fb87fdc19ee1f77263588a94130a0c770ff585eb41a62ed618479952f48055cd61845788a942bd60beb0ff5829cc1ae608f305f985a2c3ee60d2f54b08365c5d628960d4b0c365dc2c28961859782a3d0c8270fd390f858dbc2c31df11b38832bc813a1e2f0bd69522bbcc30d97783082484115e172f04d782ebc12eee661320b8bac3ccc308010697919fc165e0a8f0546a0685b48208890f84824bc195e17b105788e0fc6782168104bd85ac41162084105c082b6c3e021e2f050383504130a496105ae8598c10260b3d3f228e285c3420a2f0562b2184edfa6a290b929173390c31e6523588cb13e0c309770b97826bc175e08af0697919fc165e97a1328385eb5b7420caf06c285e14125e1e2f050987e8c18a597a18547b6904195e3f4f19e0bee86172a2f450f5a76e8616ba17ad06578fd3c678274ab26beb7684125e0a1338ee8314c3bfa5abd7ed0c7e8ccfbe3baceed0f5684658a) (ReplayFast.packedGroup 6 0x1e771a18858dc1b2e86490b24832243f5e09b31315857ac3bd60beb0bf587fac14e61e7306b985dcc11e60bf3062585f2c13361e4b051585a2c14b60bcb0fb98ec143f1254734160828bc144a0d1d0657af924155e74a30aed829ecb9ce08897fa0832c43c5dbe498f299e3c4a7121715049285a94174a092f3dca8334ca07a0ad30fa98358dde8186498fd7879dc13661e031315857ac3bd60beb0bf587fac14e61e7306b985dcc11e616f305f98312c2f96172b04cd8256c3f161e4b0515823ac2d160a5b05e5825ac3ee63b052a39a0b05e71208012c97832bc2bb609db053d9739c11121f090b1885ec5ef120aaf7fa0878bc137216b11a4085a04125e16410fb1a15c3ef130c890578823c48602c7d10f17857a415425afb56c4949bc1a821e410fa987e246eaa0d04f9c4c32241512084d06c682a843c82b589052882abc16c27faf0fc48893410f5ad898b62827941af2526f11796d62619120b410f208250414a20b610fc485a74185a0a9305e66662703121e4f0b97ac625a311898984bd878b49d01b1898f8696fb3a31308af1a188365c3ceeae410b1b60626907ae2892a5482a2585125b5d6d44822243e12ea890bb88292416f61f7b0aed87f6c3f4e79270f0b94df3b513087b7e18b8803d51308010f5885a0419b658b3056d821ecd34a1f08f144d4ec4993a8640e144d64bc2bb609db053d87e9c839e08890f84932755a42383efa44c5e443c9e17af704487834bc4e5ddb16a28815c7d0a35470aed829ec138e908904a79ad5c488e681d0b8a642261a1a4706f044c253c1aea1f2f29f9a8c251e125e99530482ac41806e201044463c27d612084d36f1b28c4fbba79e3261d9abfdc3e208890f8499895c2829ef0f584d64bc2bb609db053d85fec2bce17e70444b0c243e11a309959893c0b86139d090566a1905a7a20c032ab567427521215e5468492c54bd818d09ea849f4543f8a612eea84c794c3d2217712ad09f91415b60d07060b8b71c19a61fd33faf6a426100270956084836943d2217713db585a0417020cd0e084c2a243ca60a493e8a825ec3ef60adb0fed8591c3c2e171505d28334cfebe1ea33a1e69826151208492f4c8300c56627d2943208fd356812b2090aed9f6244701b2098f29ad0242bb61fbb053d85b9c11121f09268c822c42be2675130988234c79e98c098eef9e1f4e20db409e4e0b68c3a8131f2f0f3b828bca7e608af467887ebd63e20caf05cab6fc42bca1fc5051285894ee3a1e2f2c978576c13b60a7b0afd85fec104e0d270fd385b9c2fce89111e7a822251c82173d0b189d7ac180622a50b29857ac18466896edf8e27c497ba592f10a3824bc2bb609db053d857ec2ff60827069387e9c2dce17e7448887c24155e8e410bd887d54ebd60c030b0188a9414a615eb0ef58598c14e61e730f558792c145616b50682917342e3189f1854482124c161b1f1e518a4bc41a3ae1f1854498ae41492097b056d8591cb34a1714cf78f3bc43c1a172f4d7873bc6bc4e3f4d102b8fe1cb8d615db0f6887eec3d2215f16458aebc612ba0b9d4a7866bc6129e8af17a7894fcc115d8af18b1aa33c525e21f2f62b864bc63ca608b9051787cbc3f5e0a250b12b28c419a64aeb29758576c9e5d8cf18b1ab25c3e9e3787d14456d3c66b7a1608ea78d828d29e31e537278c24741a3adf210669613c62bd60beb0539835cc1a360a5b19628d20b91e30cb96720623c63c6228d4f878c32243ea60ca30b929099c2d8a1f890438826748479bf719a418cf041a360b1b0f8d829cc3ce617730bc58352c14960ccb0fe58356c19568d7104f2badc4188633b6f5b8c322413ca4267059285c943f12d1510fa9878c417f217230af4835e3fae3085b052d829cc1ae60d1b05f588a942d858d71843287b14dc7a1f52eab8dd7ac454a1feb3a5e9522b8ae31eed6d20615c64eaa296efcb8f744412626cbcecb8c361502e19971bfed913abd2e317853ad16a5c6159ad3d0e4b8c5c4c1a061e4f05d7826bd6c421fff0f5785abdfce181719b8a85823fce308af6b38825a43cd20a97043b87a3c146e0cb904469b7bbace30b2f4d5885ce43e7208b9065c836bc2f5e1f2f7d58825dc1b2e094f05cb8794cdbae0bad0547957bc195e16370b17828bdc162427f2375a1ac49e061de50ff2a46c50b625cbb6c3882b6c12f60a89048e834745c9a231eec38c200415120b5d0f29820ec1976087b05038259c123a0d1d0669a4ec4a87e0a490aed835ec1a4e1fa70f6d82c1c1a2e9bb10b48835442d0276910f58830e419661613059e83554de5d9bb184008794c19a20ae10b4082bc41612174d4ad864ec610021e530f48823c5a3620cd1058482bec2df60ae10ba68576c17b61681069387c1d2b630b2d0696834cc3c420b38c2d8c5b6c13b61edb0aed833ede36265f32a1f87a444c41f1b18f2982e74db7dd1b1f358820032363080105448305c142e16170f0b82b6c3db615db0fed832ec19f609db0fbd8347418ba0a497358c7a442d52e7d1066861ac715623fecfd58c22b4ead5bab18fb1917343e019ab1854782e5c12eec2b0e558c5b4515631e53065d87aec15b60bdb060b8369cf975c2b18bd78365c3e5e0d0d3ab5822b59962094f5b90732c6129eda4142587d2c63bd60beb0f39835cc2eb60a5b197887d4b0963e8b136ebb6f44175ae0b1055b7a2c618fe0bad3ab5722c62d4e09a7056d8576c12f60a7b20f7782c66c025d2f217e8585b016317610621bdf437e631fff0f57822bdb6620c730b39825cc14e61e7306b982fcc1a3616cb0b4585d2d4a821e9944e076cc66662d7c104bb836bc3e5e094f52988d44415121e530fd7827b5b2620b2f0f17824bc2d5e0a2f0fe293a2c2bb609470b0bbc8842e2a1fe30f528f8034a630b150fd7827b5b2620b2f6498764c616f615db0f1793a2c125dc9318b5788b0312630d5d1b8082b0c3efa1f3d0fee784c619121fff0698878c4dd460c6d0fc487c042d3a17110694738c618e6085b199887d4c3f060ac368a8829c4bd2dc6318f38834946e62)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16651d828322c14e60d1b52a0834457851a29986aebe264f52eb2e905f98302c14e608f306a5857ac10b6089b19628fd543fba0ac30fbe8310c3f063c0afc4cc3444df2ee0995d14a02c5ce821e9905f98302c14e608f3044da3503c1331e650bb28cb1456aa0c5b0b2d829443ce617730bb085b2c3e961e9966a06dc66135e8b19538c87ea42c6da719d68c835d55632162f0547bbd24f73a58b305176ac66188617617fe862c67a232ad1906bab4c673a3209210b1782a3cf73a58b30517947cc658acf40ce8cc58bd03120a8ed68cc2a24146e093777a492dcccfe67b9d0fda8336c13b617db172f82b6c2bb61fdb0ef38585c10ce165329bebb3a4b25dd1198b1ba446777d20921199883484e6ce0c730b39825cc16e61f731a6a829cc3ce60d730bb9823cc189617cb0b958346c12b60a2b0b458296c17961feb1962b78858832f2210bf18204c1426162f0497a9504145edc190aed9e8f3b8330b5d0fd39e49c167a0c230bd19099c3c5e16c50f628ab04d0fa1f52e20cc2d742c5e0aaf52a0828bd9fd274a306578576c3f4e79271c2f8308c2cc6fbe9049788bcc9d160c130f1782cf41a62173d0af487de39fd3a9c10aed9e49c70be0c2304d182e8c2cc622250497befa6bf2e2f6addf4ee8c418060d756f60a5b05af820d5d05aea4f05119251f3629082fcc2fe61ff304058302c14e61e7306b985dcc11e60c730bc5830ac1ab6170b06558226c2c5e0a2f7b74b3ba51d52092f3a518576c3f4e79271c2f8308c2cc60813213382cf410ca173d0bd187f743c5e1f7d0b62a41441a09cee9a6be8576d5381f6e98557a2ba4195ea9c10aed9e49c70be0c230fd18268c17461e2f1112ba5c585d2092ec574c5ab53a41f2e98fbeab1a365d31e510b288930416c22ba4d174ee4842e15c2e98f389099cc3ba08657098773a616ba66870f297b3a610923f4d5a04733a769d21ee536838cb1369d31e7106928f455b1d20a7306458216c6ce27f6b2473763a61a160d1b0b0482b0c6ce20c430f8087c457851d0e986729f72b21d316350686bf1a4135e0d970f3bb35a41242a76936ebadda5e0a2556b54b8a39036ed3f0510ef8b45a59c8244b0d3b4c300c2c0622a50af5877ac17d61feb0539879cc1ae608f3068d8792c2d96175b0ba58296c3ee632c5175882a3d0c820aaf6854abd242c5dcd69db34ac5a58ad2a971180ebe5a4e1fa0c034320715a7b2d28e4136eb7e5a6bc4e42fd2ab5765a6454a0caf0557a39042bd60a730f55a49a362d3c8f10b1b745a61512a9715754a1904f1e2544b060185bc411e25e9905249dc742bca31b50b6cadd236cd3f05136eb8300c454a0caf0547857ac17d60a7306b98342c3d56168b1b38b65c4125ea2690557a49a6172a1f550b5a689a752e20a133b059789bf8d3084d7754826bc1b2ecc6905476b1a64142447ce634ebea43ceee86936eba7ea4135aa9712f138576c190e0b8704138349c2fcea9a8f434c300c454a15eb05f587fac14e60d7304798342c2d161f731b38a96a42bb6e7a92f1367ea6dbae09ad05576bea62e421e770f8087dcc11e61feb11529905bcf530c030b0188a94151e1e770af5877ac17d617eb0ff5829cc3ce60d730bb9823cc1a161eab047587a6c2d16096b0fb98d9c54b5215db0b0bbd6a51b53d3d105577d6a63ca609ad0faa8ae1c1466388cd2d4c5f9d3352165304d687e8dd2e21e2eccd4c300c9afa0aaed4d4ccf04155e4d7d70d4879dc125e3f4f6ed0786a616ba0a1338ee9c7ac13e2746f0efe8268dfb41eea98ef8b15c35d530acd69e8bfa831d530a130b528e17c2bb6094718f7964bb4d53e8a904908253c1a5e1faf0f2782ebc135ed2a9595472aa61a028cf106ab7caa61972dca8d954c5cbd6151d2a9d15487cbd71523430d154c7cbd71520d970f3b858ddb9531f0d0b979ea5c4c5615eb05f587fac14e60d73047982fcc2d161f7335e3612a6f52ef64113156e2a62d1a79f316c49789bd153094f0f27abca42e5e1faf5854e33c4115dd0a985618310c3f061e990fa988284114a0a9d06a0824cc15c61f18d794c58d57d928c29799487c5412ae09f705cf858fc127e1eef0b9fb9f243e721f0d04d99162c93163b056f147cca726520a8f29f9858db26530c890bc8832e43f5e09b3729485d14118a0d9f0baf8337c3d1e4f031315877ac3ce616cb3cb3794a6135e892906808375ccdfa262b0af5829cc2de60bf30f86b5f431253172f05d7879dc2c5e0a8f278192d2c8b16498b1d82a0b055c51de29c1609762cecceae298501898ac3bd60beb0f39835cc3c9616cb0ba587a64f1d6e740fd14c2d041819ba2986a582d2c2e961f4b0539879cc1ae61773068d85b2c17d6165b0561a24c478dd82298b328ec1578530a8b0f45879cc2ee616cb0fa58a78318531df10fd7826cc108a0d977de4b9f241a5e172f6f108300c175ea82904d7b20a350531f390b17720a64c5615eb0ef582fac14e61e7306b98346c2eb60a5b7fe4c58bc2c6e473d122f8576c13b609c70fd39412c155e090d6018911f3cf93080105ae87a54132a8ac8fde4c32e43f52f3c90f8a827dc173e163f049facb23e793c1c90b9783575bc420a037ae487a0c3c1e17ef0f868d994113608f34560a2324181689c0fae4c2ebc4c5615eb0ef5829cc3ce60bf306858346c2d560c6b59648280416ee284b0f86836b417aa0d1129b98294411ea0ac2e0e4c367c2ebe0cdf4f646fb262db20d2f5b6467b26108a1fa96f109cc9d1d93262b1ee885cab6d931e77040082d7545921f150f4a8265412ae163f049f85cfc1366e2c95964a2b26116e787d19a26cb2619721f0d0fd4b0703c593ef4904c768b26135edf4905d78365c151e98c90b9787ebc1366084545908300c8e7a16372f139776de6426fdb0aed836b4138e504b05576632619721fa9058685cbd819188c9864585a2c14e60d7305f9825cc666293c0e064f7b052d821faf1315af0c3be931df105d7abd23de9309af57a4fd2242f5e094f0f97add2733124f0306018793c121a172f5184858d4ea16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68571152857ac17d60a7306b98346c14b632c552a066fe71372f8f9040a8f8d4f7ba0b970f2785cbc151ec3f9616c822bb87f316350686858dc172e0a8f7754b2be533f215db04ed829ec2fcee1f9387e87c259982165306019b75d1c8289892fd5667e6134e16172e37825751c826857060188a5571f23384f0fcc2004151209db053d9c3f411121f095d7cb5be415a20b290fe085a0411623cc4eb7cc2a243ca60abb0f6d85c9c2fa609c9044e6ebe6100228c705c0986bcf72e1fe0e57cc200465a243ab32f589014ac164fab04a885b842bb61681053d87c24df1669af0bb8a39043ef66e6b342b87f6c12ba0c030f0b8ce1389f330c704bbbe3e6172ed8d8dc7cdc3f48b5dd8f9e7ec82b4331f30b970b978365de1f20977506c7c3e63bca0d450b2282514618e34310457825dc135e162f0517879dc3c5e092f6ab8826b5e0a20aaf71bc88a943e6a0cb505a1857ac3fd60a730479857cc1a1617ab0fb987c0414e21ff10f1882384f565e3798f29a35e412422eb148d8831cc12e60a7306b98346c14b65ca2c6bcc357580f2be790639859cc12e60a730f39835cc1a36e0790ef9831ac1436175b052d85e543c6a1fdd3fb187d0c3f061f5306719864c82420c90df3cee9e41a36171b0539835cc19e60dab17a2835743d6a17950fee87c0414e209191be2b454374f30c8906aebe1e42f2a1e350fee87c0414e209190fa187e0dc8f20a73068587fc43c628c790fa98796cd2c608f30b888cab318f30ce330c9834143c3617730f15791e610d60c1b042d9064c3ea5f87986aeb81e414e60c1b042d9718c3fba08d50fa187e0c3ea661930f80781e63d5662630f5a701e62bd60beb0ff5829cc1ae608f306858346c2d160a5b0fb982a243e020a710ff8878c4123a2ac13b519d7cb77730d2f0f278365d63721e85067285cbc175e1e7705cba4ee61aba8db9068787d742dba0db71b32825a41a3682d905399c3ac74298db9f418aa5c56b730aaf0457825dc2c6e82d967a88346c14e615eb2f859b75d1c8209ad775482a3b13731e6904b4828db63730baf0b97826bc3ceee831045782e5c12ee16376f5cffce42c8a09451863824bc3c5eab396ab8826b42f5af4b919e08e70509e23f4f1758a32e42d6632c5042d8316c14e61e73068d831ac13d6e2b98644835743ffe0cc305c187f7411aa8bd10f5a836742eea55f2c65cff5c57ee1f4b9865a88a94120615eb0ef582fac3fd60a730f39835cc11e60d0b0b958326c12b61f8b0b458296c3ee632c578788f204164a88f115607fce752e290e9165a8310d76720a8f7754a3904925622a50af582fac14e60d73068d8296c658a0ac2dd9cc77c55672afa9512c7ace7f2e222a4d59ccd9c4e956168b179897c2b66730c890f1782a3c125e09af0f3b87ea5746296c16f60a232512720a73063985e2c666293c16290acb65d2e2080b0bb9832ad527209e5709885b14571261dcd49cc2c942e4ace30c49cc322417e60d8b0b958256d2782333104b9835cc14b69639043282c942e4a42670fc487d4c3da60b610f1882b232c730c891e40827943ea616c5343e87e237473de21574cb9d03347342e7558c85d859e821e650bb283394658a2b5528f9829442c22418ac11cc7b9501628228de1cc2484172e1fff2f1e8cbfd1fb21e4f0597b3f642c6e94398fd485cbc161adfd911609052c3ef615db0fed87e9c2fce385f3c938785c993a86d93bbeb73a4195e0aaf0f1785ab41a62aed8efece0b653fb396c17cccb5f0485cdcfd98b46bbb631fb31e4f0b9782cbcd516d8594f6c878343f6a473d38cbbaf643dca51f319627af6753b20a8f3dcebdb6419b609db0bed8b97c125e51f349e082b6c2bb61fdb05f985fcc10161de70b0b8219c14e61e730bb98594db9d20c8b06ad832ac18461e2f213382b155d3242e6d4ecc7aa42cca0b651d82b616419161e8b053985dcc11961f4b4f6c87835f1b25eb2cf6cf0b64151deed984b499a735db30b0d696c73b6610e26cb0c76cc7e9db9b1f6d9bdcebb36413b617e5060a834542bb6da30c36cc5854458279271c2f87dec46f2537cd56cd052c94b9cad984a29e49db9d2385ed96cf8b641a15d2d9b0a387825c5b30a73517468b662c2aed20e16cc351496e582d9d35485c4c175ed8d8ee6cde49cf13a385ef66cc794cf73a4f5d066d8276c5cbe0adb0aed87f8c3bce161734288334bf1b30d114058af0a3b1b31e4f0b97ba36788b21f39045c82b9414ca0d650fb287cbc1a5ea0d986baafd646862094f361d6fd662c6a170d04d78d0c41b2e094f0b17879dc145e9b590547b5024e1fa09db2eed8576d52e2573f3a5166d663be2cd59492c82d74bc4e15db069387e9c2fcead5978289b75daae20c030f178294c2ca61ffd16726b567f2b21e52e6accd0c524b25e270aed8209c1a4e17e70f298253d22b2f959d4ac9b75c135a0aaf67f0b93c352b30c034cd48594c135a1fa36ab8878bb22b3178d492c9789c2bb60d270bf38253c2c5e0a2f792c9b75daae20c031152878bc14a616530af585e8c3f8a1fa306d1829cc444a254706578342c125e09216cb87c966135af0516a7882abb24b3ac59512c78966135a76cad12cc253d52e20aaf04d69b75c454ae7a910f2832bb58b32eb10fb9823cc3fd622a536eb826b4129ee3d10557711661a5e1f2f04a7b616370b30d1d6f907616721d2f05905868c394f1661636c42cc2484b679f059b61d822bc1b2e1e7772cc8239419ca0c6506ba826bd673216376acca02c41a22e7990bec87a6574526f973f9779e6615961ecb0539823cc2de60bf3068d859ad65d20a510561823d5f4520aa0d9ccc58dda6320d850bc28794c2c5e092f0f1793a2c2d4a15db04a38585c2e2a0c25066987f8de441d59986c285e157e61e599db8cb6a64135e16377cccc35743f5296c15e18ab0855d32b2e91998831cc2ce609730539879cc1ae60d1b0b6585d2c14b63f550f4cbcba5a3a1ae9986ae82fcc18160a7304798352c11361e991faab474415861f7d0fc18a2b3b533163704d7a8a643dca) (ReplayFast.packedGroup 6 0xbbb0fdd829ec158e09c70af5877ac17d609750f3a829cc3ce60d7337d78346c2eb60a5b0584bff2418823547380382ec37ccb0c890f86ade95ef4ade211315857ac3bd60beb0ff5829cc3ce60d73047982fcc2e56095b0f25828ac2d160a5b0fb98ec14a4de54731e40827943ea616c55fa07099760ca1f0d6e3282485e551dc65b8f3abe941806262b0af582fac14e60d7305f985a2c760a82c15714858bdf74ab6c91b008305c15b6087b0b638222512821f08d832c58dc8e96c43157d2898ac2bd60a73068d824359ea22b8115c89ad5b5f4bd0310472825952e41f7a58490a12a36f4b498b22c583494760abb255714aa0c30f4b30c777927ee9685ce0c430bb0aac657981eba58597826bc175e16af4312b0e942c6e1fa971d2c7c358382f998e1d2c5e4412d2168d545287a14142a1e155cd2824857a42f0a5055787ebd5d0a164504a282434125ecce90f176e697bc42245f114d8300c2bb609db04e387e9ca0960aaf0486bf2943f5e60cf656c9267492ba1e2f0497832bd69d20d250f38834c5554a0b651b388322c15160a730f3985f2c12360a2b43c2bee141605aaa5b895b18c4e1760d0b0b8585b1414e60d732fde8322c11569638fe52c5c4c4c560a0306d69262d118a15eb0ef582fac6ce230bd0539879cc1ae6548b068d8792c2d96175b0ba58296da151a8a5f792821159e4af0a584909e7cd7a4209db05578576c1b5a161736eb8d8044c5629e538657bc963f5eaf258439bec139e4b084545908300c4c56c8290af58b2d414e60c43068d824341585bb258562827951d929140f592ed4943d0a1f650472833942f0a0d85042287cbc175e16af059787ebc10e6fb050f06bd49588b22615561090b9bea4bd93111606d4963e5ed52585d782cbd538a09af0b57b9f150c4aee25058a8585412d222c105bd87dec2bb61fdb0fd38785c2c6eb2c90fd7b641595b279271c2f9e2753189ee25fd1287ea565921faf043982435584242e7488c85914128ab338c312c26cd0709fa25930a858dc2c5e473d122f8fe2de64215db1b008276c158e09c7416c85fb4afae0caf521285c4c13668b210fd68ff6c4c560d950af5829cc1ad688c518e88c2f3484b83850fd79833dbc424c9d0b2282515d24209750497878bc155e0d950f38834c5188a16651b388322c1516168b04c5829cc3ce60d730479835ac2eb60beb0f2d9268c1299e7c58b9c822e419720ae50b72829941acae8316f108300c2c6e162f051791cf448be3f8b21b58e01de6423e2d0aed8d80412ba281d04e385fb4193a0caf282582abc2d5a6f3b7ce287ebce2562149207d7e7164c5615eb7a58829cc12b678aed4e2c2485458a179104b485a34f3e6261504d7858bc2d5e09db180e953f42bb60aaf1b009789ce19616ad0bf6b43a4dbae29e5131587ebd358a08b90572829941aca40facd62c5914128a092f0f17879c41a628c45286e8d9c46c4a0d0ad162fb3142e720d15050a898542d5e09af4a627b316135e34310b1b85abd498a0b150b0aa5317518a94390fd769317518a1faf0439ba3642c8a09457462663163c1ab338f462c7c356671a8c584d9acb23918b526f70226231619129e450fd7898ac140616930549857ac3bd60beb0bf5829cc3ce60d730bb98342c2e56095b0f25828ac2d160a5b05e58d9c5068af3450538821c44eaa1f892133821942d8a2534f9a2d099c10ca1e05068292cf42e320d410ff860d161a4a262b0549857ac3bd60beb0bf587fac14e61e7306b985dcc11e6172b0b65828ac2eb6168b0ba58296c17961f7304f2b4514137216050b0c87c03a28b0c891e4085b14158a1f530fc487a6412661e290bec679163f5e262b0af5877ac17d617eb0ff5829cc3ce60d730bb9823cc1a16172b04ad828ac2d160a5b05e587dcc6ce235bd06448582418121f0106a0b311410ca0b250fc4878c41372296f0f899099b988be045190a631161a620c09068582c2c2e160a730f39835cc1916178b0b25830ac10b61fcb06ad822acd1ce90450b9296bec3ea59045cdc283223c08b0c891315857ac3bd60beb0539879cc1ae60d0b0b958266c1456168b052d82794790216c50fa98b52c3f1187858698ba503f70b0d5d0fbe85b8c1a099b8584f28f2045ed616c50fa9b5884ddce1f88e9c2d17344eaa2f6af1c2c361569e1a3859ce09d2ad19718385855985acc3cca1765067287b94658a2b55042d8316c14b6165b0539879cc1ae6177306858232c3d560d1b0635827ac12e60beb0fa587ebd630b0daf0bd7ac215d50a96857f427061612d230956c6c7fa176d0a179104b49a41c8e7aae85845787cbdc242a92121a76da162c6ed6858586ae8c32d0b2eb1434285e44111a467ec342fa0c4dbae09ad0686b8ae3350b179d1d487aa17d90a163535458c31db1b2c2856942c7cbd6c0a16370f06b7ae3850b088d19108a0c482461e51394590b9bd90bf88544dc8c31c2c6ed485239ea6fe3a90b080105ae87a54132a0a8146048263bf10b30c7054787cbdf60a1e690f069c65db0b26f972f596c2162e8622a50f9797c2d9e0a30c70547bec143cd2473d6c2ca68e5f132b2e8e782e5b048e7a16375b02825a5c242a921065782abc2d5a712afd82fd814172ed9056c6c8365c1a5e1e4f6182879dd260a9ed9045764c16111a09af0b97b23c3860b1fa94e82879dc135e172f6702674162e5e08af18ea879dc135e090d4fec824846662739d0aeda5b04678209a70601af083b20b1ea90f3488b0482961f7b0aed87f6c3c2e0d2f0f278365c2e5e1e7704d782a3d9c0a08af442ca3b64813a9438e702c22343e429620fb02c2e5d6c0b0d2f06cba6fe43be2e8316302c20041512f8f91f1a9ef742c6e2cb50f2785cbc3cee09af7c02822bc63aa6b3b3d859cd9cc19e15db342b834ec117616bb05bd8269c2c2e0c0304ae9b8ac12ea08810fc0b63e419520b90fc02c58d42e1a0c435bfc8213555b215db064382e1c104e0d270bf3affe4dbae312f04d68bac55351bff98601a66a42ca609ad0fd1878bc2f0aab396ab86dfe7e0a2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5906ce9ac79dc12ee0daf0b57a54d31a6b0cbf5eeaab6553baaaa54ca9ae84d5ac6a1e850f278cbfc1b2eb135712aa33c5ccaa08ad0f9782cbc2f5eef24d89ac58d5c26aa1550fd7784d62e26c3d4d09ac78341b2e1e4f197f85a35ec6a8cf1732a822b43e5e17af77ea7d8d6738233c169ca758d7cc6a1e4f451a798d63ffe090104ab82b5c3daec2350b89a33c53baacaa941ea82a5b146b1e77691a836bd2469d2358b89acf53246b84350f3b8253d846b32ff0f9785ebc1b2e172f5a1a8793d88aadf95521a8c395dfa9b4358b1aa90d4105e09ed430a690d724aa08ad6b2a610d63ffe1e0d06cbbc0d416020a77057b8583c2d1adbd4f81ac253c3ffeafd5066785e7c3f3e0b5f0b6fb59542d1a08ad062fbbf566782af94d7eaccbfc12d2168d0f27a5f542e5ed654cbeac22b42e5e1faf043987cbc2f5edeb9045776f562e0209f70b878223d3f2a08730456aeee367ab172f4678836bc115e097761eae7755aaa983d58af687e850e29bdd5847fb8d54197d9dd5842285abc135e1e4f6aea8cbfbebab176d5e90a1c53abab0d970bd7a4954115abb5505f5835cc2d16367154eaba0c503a9a9d58456a715576aaf4310af587fac563a0a730479acd546e9581d58f2982cbc115e1f2f0b1b91cf5a02a08ad057685db538aabb55065782abc14061e034462857ac3bd60beb0bf58a794125e0a730f39835cc2ee6092106858312c119617cb0b95835ac1336095b0f2585b2c2d16174b052d82f2d4062367143aa8c2f43c5e90d50b1789854133216a52a7e8d8044c0e0cc50fe283094145e9971066964357ceaa1e99105087d4c2c460b9347aa9a5f412620c1d06048273414998f55843282f1413b22ac105888ce53ceabc7550432ae5538eabdb5504f261d5796aac8c511796ed564c569c54edaada5f4114a1f530b1190a1b96ab0d3105919477506a9b35585f98342c3ee69c30f1aac235c181e095f68aa60d562bd60beb0bf5829cc1ae61773062585f2c13360a5b05e5bfd03aaab0b9704bb85ebc1b5e172f197f87cbde2a9b955864482794138a0dc50fc487d4c3d3af4b0f8aaf80c56029b1558f86bfe53a2ab1fff0507bc6542efda1558bd7ad95382ab0b5d0fd7821cc13dab655069e9beac149e87150ef38ca04f739b6558f97ab653acaba6550b1ab995788aa32fed32ac365c3cee094f712a85ebc12ee1f2f06d7bc95354ab1fff0bbfab65419fdf2558fff87ebd5b2a1eaec92ac7cbd6029e2558fff82afc3bbe1ebf065f82fdc1b7e8054ce2ae33c465fec4550bd787cbda02a176d4a2a7515613da1faeca2ac26cc108a582b055771156ead608aec22ac34c416461f9304cd8366c3f360a730f39823cc13961fcb044585de4181222f305388ce5300abdf95680a7fe56738233c171ca77e56115aef94cfcadd7ac3bedef95baf5822bb5f2b0b2f0fd7a0e1410e6ab950ef88bac4135ae8317dcaa36a58c09fb958f4285914128a092f51c2878bb572b89b9054783515a50a93b943d274e563e5e1e7771cafca546d5a09776aca836bc172ecd95047f832fd5b2b09ed580a736576b2a97150bd7a40536b2b08ad4c4a75657b32a0b570f5f836fc197e0bbf580aa2a55fce1d9958fd7a6a556d2ad1950fbf823fde32b1f8f0af6ac053a32be1950456ac253c32b97154f4a8313d9e2a09210fd09ea5c176d9e95c80aa1c54149e09210fd09ea5c2f6db69585448312413ae17d70b4b857b5f62a09210fd09ea5c112d9a95c54a82e5c2f5e0daf580a62a56115af094f94ac26cc19ca1ee519628216c18b60a730f398342c18d61faf04bba125416aeb895045687db4478a16ed045f87cfcb2964aab0f806125613da0b975c4ae5c556e2a8624cc4aec254ebd6f0950fd7827b4115df0958422b7c53612b9095504a87ebb212b09ed319988f13412b8cf17f38962bc2bda7e6b3dc577c56bf5e1793158e8e7bc6e95cf1586d7ac0550e2a0dbedb8ac7dfc11feb014cb8ac7ffc16be08df0b6fae8530e2b17af7d8ae08541a5e0baf04d787ffd5a2a16e5718a8295c2cae1ef75d0a82d7bc62b32ff04bb8793c1b2e172f0f3b82e5d0c499d15f0909c33c10edad158fffa28552c2a1f39065c829941aca1f650f5782e5c165ee83104bb85cbc3c9e343115c08576c1b2e162f04ed82b1c138e1fa76f10953f4700e0c031b009412c12ba0aaf2beb83274195ef9c50fd7b9f1589f1961585cba9853cc2b17135792698561b2e32ff430ac25ddd42aba15857b8333c2f3eb014f50ac793c2e5e1e7763b2628562e720d9704bb879dc3c9e32ff05cb85cbd6029821584bb87ffdd82a0cb9239e87abbd82b0d2f06ae87ffd482a0bdd0bee82d4c17aee8150f7f690563c9e0b9706cb85cbc135e1e77580a8cbfbd02b1e7705d78365d602988158fa98328c5215b0158b57b4056165e9015c312b1d943c1a08af0b46a57943d0a08e50632a8f943f5e08450fc282e15cfca473d71f2bee93cfcb7e6b0f34a9aa46c020c170b0b8785c15b615db0fed821ec13b61f7b3dce9702cbd820c1ef1f2d162dbc51a3e58439b57943be21e69416c91cf56bca9a394058834457452e79914f06d79667824db6eaf2eed94151d95e5c8f285c4c10e6b9e50ef8b6d956a49b9e58547879a41a8a82d95e1c858dd347280b10688a08e5747191e58fd7b7b943d521e690547858ddc74ab524ef72e739509ca0a8f0b1ba12a41242de211315857ac3bd60beb0539879cc1ae6172b04ad828ac2d160a5b1d82be265f74a162f5f64829143c8a092f0f1797d2ca4de1f5320c58358c8b999ce58f0a8d804182e16170f0b82b6c2bb61fdb043d8276c3ef6f8e54272ecb242c6df8e5ec72b40c4151dd8e59315858dc2bd61deb05f587fac151e0a730f39835cc11e684a931739702c11121f092deb85cac12b60a2b0b458296c3ee653410f1782abc125e526f5d5871d9736ca1df10457aed97d64adb658b6cbae9336cb6a8b43d285c4c115e08010547b09943d0a0a150f0a829143c8a092f0f17af9942c6e474b15c088a6dbc4215db0601898ac13b6) (ReplayFast.packedGroup 5 0x96905cb82cbc2e5e17af7fba85ce43e7208b90572829941aca1f650f9782ebd37ea08af438aa0f5547ea474acdfae33c5a7ea1faf0f0a877941a8acdf5186374fd719e21faf0439a836347eb172f6e7a87a14142a16150f0a87794129e097766fac2e5d0bea0daf197fa97d521ea0cb90f5b697d62f5e343177ba617d62f2216af197f836bc165e1f2f68fa858d42f5ebf750f9cb5493a3eb08af4678826bc3f5e09450bd7afdd43e7208b9057285b9414ca0d650f17828bc2c5ed57104d6bc144155efcf50686aabd412f60adb0b53a63e575e1aaf58544bcbd43d223604f97ac2004151298f9655882b843dc216814d4282923f9eb301d0f06a63e3b9eba8f50f9c822e4129e0daf0b5787ffc3d5e097705cba63d519e21faf043982cbc686217af60c2663d6115e17af75926a3d6129e0daf0bd7825dc65fe0b977fba643d63ffe0cd7050785dfc11feff758b57afdd63c9e0baf06cbbbdd6135e0b2f51da858d43cee83750b97ab6d519e222a5060182fac618e0d73052d8cb143e5e1faf0439834359f6a0a8f0566879a43bdaf7510bc8ad6e306eb1df10b97af5d75b6a8cf1060188a94120616030af5877ac17d617eb0ff5829cc3ce60d730bb9823cc1a1617cb0b9587aac19360af30fc58792c145608eb0b458296c17961f731b388cb145d621f2f0fd7821cda0eae259443a822b4116a17ad533a85e456ea1a6758f29ba0c4155ecfb50b1bbc1443bca164504a2b7ae4125e1e2f556cae1642bb61fa70bf3bd1d413ca8815069282b4c2c5e0cd3731082e749d020916fa3ac32243ca608650b6287b143f121f530438828cc3fe20cd30fdc8268c3c0a16630429621d6a916e385207eb3ed3a0eb1e850632836159f6a09ad47da832bc2ddae6150f06bdd442f2293b8e7daf4ed4155d8fb5868683224b2fa50dd75da824c416321f010fc485b542d6a1ec106268c193d76b0c89286e824c43e021f8905888d3aba76b1f6d516cb02d5cc29a3b58f3b87cbc115e172f56cab5554b72a9dd50fd76b6d6172ebcb57cda83744192e1677061bb16d5ad6a0bf6e2dac58d5ad0ad554fcdac793c16ba1fff70da824f43dae090f0b7f82edd236ad6b50f5f646d62c6ab154f0daccbfd2d6a08d70607820fc11fe1eb75b5a822b588aa1635552a826cd1a69b6b5d80ab5ad6111ac8f0cb5ac79ddc56a0d975d5a858dc111ace40dd5af2cd524aae2550bdba2ad567aa17fec55ac5c4d256ac15506a28293b256b1fa9481878ad6115a0d97415a70ad613669dd4c15af59541366d234de5ac5e453a6a0ab30b59826cc3cca1765067287b94658a2b55042d8316c14b6165b0539879cc1ae6177306858232c3d560d1b0635827ac12e60beb0fa5825dd0169c0b58f06b4f43016bb7350f279d7ac115a32ff0fd78365c3cee0b2f0b57ac6136e6b32ff04b48793c1b2e0b5d4d9a824f4121e1ebf424a877fb366bf335659ab5155c4a9cb35dc4a834fd24a9f335857b827dc181e170f0447877dc13da168d41eabd7553a2a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd650fb2822bc13da0aed0bb68d0c4135e17af0fd7828bc2c5e473d054782abc195e09692a7e8d805341a8c0d21b58f8b419761ebb056d82f6c12f60d475086898ac3bd621e541aa879cc3c5e1e4b051587f142e2a16a55206824bb421b0c890544976ac785a099b0fcd829cc11e609cb06158222cd53a84550f17826e43f8a17151d1685a941492092f0b24a5033341b820d2ed58f0b53c422cf306cd87e6c3ce608f305258222cf69609e8c106c98ac3bd621e541aa879cc617a1e4b0515a9033181b092114f29aa744c5656aaca06c7e243ec6ced8d206c7d8da709c40d8ef6857b5301a16bf1598b1153301b8cf10fd77a0361b2e0daf0b578253c12ee1fff0f57a0034172e17af1a18bfdd3001b) (ReplayFast.packedGroup 2 0x793c3cee0d2f7406822b4129e0b9704bb85abc3e5e0daf05d787ffc3d5e172f06cb82cbd881acf0d0b1aa60343eda16ed0547826bd3e1a17af0fb2af5d33e1b0aaf0657bace588a9cf0df386bfdd41b7e0a4f04f6b0ad42ffde70d8b9c87ce411720cb9057285b9414ca))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 2 ||| pos 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| pos 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| pos 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110)) (b1 : f 1 = true) (b2 : f 2 = false) (b20 : f 20 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b110 : f 110 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 40, 65, 77, 79, 90, 110, 113, 123, 168, 193, 206, 221] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| pos 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 4 ||| 2 ^ 40 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 221).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h221 : (2 ^ 221 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h4, h40, h65, h77, h79, h90, h110, h113, h123, h168, h193, h206, h221]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 221/2=110 by decide, show 221%2=1 by decide] at ek; simp [b110] at ek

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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b2 : CertH5.Sinz.extAssign p w 2 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b110 : CertH5.Sinz.extAssign p w 110 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b1 b2 b20 b32 b38 b39 b45 b55 b56 b61 b84 b96 b103 b110


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xf5c075d0dae82d700d761d5c0d5d02ae8257005770f2e072e8197434b814bb012e0e2e831701177801703e743ffa0ffc07fd86ff02ff407fa079c1b9dc1738073a1d9d06ce02cec1338033a1dfc1e9df074e034e82a741bf8393b064e024e8227401383e3b817f067f41e3a071c1b1d82c700c740a38023bc3c381c3a061d050e010ec13f8183a081c1fedc1fd80fda1bed05f600fec3bd81bda05ec1efdf827b007b43dda0eec06ed86bb02bb405da1cec0cedc09d811da00ed077e0fb6c0ed83ada096c06fde1afc1e6d0536809b071b60c6c046d04360036e1fac0fad03d682bf06eb60bac03ad0ed606d6f816b026b4035a1eac0ead81ab06ab4155a02ac02fdc395839fa0cad02560456c01583e5a0f2c072de1b2c0b2d0196874b034b6052c092d00960f16e0e2c062d0d16833f028b6022c04fd0e160616fe08fc042d0416800b003f61fcc0fcd03e687df06f3705e601e683df43b981b9b02e604e6807307b3781df03b340d9a1acc0acd87330333436fa04cc08cdc01983e9a0f4d0da605a6c06983a9a0d4c054df04a600a682df43c981c9b03260d2682934049806fb871303134089a084c004d87e303e340f18371bc1718071a1d8d06c600c6c1d180d1a1a8c0a8dc0518191a1d7d04460046c0e181afa1b0c0b0df80c3074341a1a050c090d8043038340c1a0a0c1c0dc1818081a080d00060ffac1fe80fea1bf40bf5e1df40df502fa867d027d601f41ef5037a0d7ae02f41cf5067a813d023d61f740f7503ba0dbaf82dd00dd43aea0d740575825d079d41cea0674057dc12f834ea0a75013a043ac00e83f6a0fb4017de1e7c07b50dda80ed076d605b409b500da0f5ae0eb406b50d5a82ad00ad61cb40cb5025a045aff005a0f9a83cd40e68366b059a019a874d41a68126b804d018d4346a0a341c35830d020d43fa81fabc0fa837aa0bd501ea0eeac1ba80baa09d500ea0f6ae0ed406d50d6a82b500b561cd40cd5046a006af87d503d540eaa1b540b5580d50355412aa0e7c0155c3ca81caa06550d2a052ac04a818aa04540855e00541f9507ca82e500e561d940d9502ca04cae01941e95074a81a506a560a9402950e4a064afc0928012a1f15078a038ac3628162a067d0d3e053ee03140915008a87850385606141a15050a010af013e060a800543fc81fcb03f20df282f900f970ef202f28279438f818fb023e043e83b901b97c35c815ca007d0fde0672c09c811ca00e507de0fb2e076403650eb2835901ef60564096500b20f32f073203328699414c804cb0e320232801903e9703d20dd282e943778177b0ed206d2816900697f0752035286a941548054b0e520252822943e481e4b81c906c94164a1d240d2580ef076f40a48124bc3c481c4a1a2505120112c1848084a08240025c3f881f8a07c50de205e2c07883b8a0dc405c5f04e200e287b141d880d8b0d62056280b143988198b813102314018a0dbc1f4583d101d143688168bc0b78068a0d4502a204a2c1378037a1ebc0145c3c881c8a0ebd0d220522c0488388a0c440445f8211001143f0a0f84078586e107614130a01841e85c0d08350a0a8501420e42c1908090a08840085e1f040b050e8281410241601041e0507020302e1a040a050e02830101016080400050ffc07fcf81fe02fe407f21df805f9867e027e403f21ef80ef9c0df035f20af9017c0e7cc19f009f208f800f9e1f780f7903bc86de02de606bc1abd0ebc02bce09780abd015e805e072f60cbc04bd073c0d3cff809e071e418f204780879801e07ee41f7207b81bb9c177007721db906dc02dcc137003721eb80eb9e06b81ab9055c80ae072e60cb808b9005c87ce022f7039c059c80ce41a700a73049c009c878e038e7c0c7034720a39011c0e1cc107000721fd9005e07ece1f3c07d90dec82f600f661dd80dd902ec04ecf00ec0f6c83cf41db00db30d6c056c80b607367066c026c8236401b03eb307ac03ac82d600d67e1d580d5902ac8256005661e580e59032c8696009670e2c062c8116410b000b30fcc039e86cf02cf786e6076641b32033c05998266006643d301d3381a606a64153202981c99812606c6416300633e1d180d19028c8246004661e180e19030c868602867010c0e0c83064083010330e9e000c81fa06fa782fa00fa43bd201e81ee983ba01ba435d005d3833a013a41a7a08e800e987da03da436d016d3f80da075a41ad2053c0569825a039a40cd20a68093dc38d018d20469009e0434c3c781c7a06a81aa9e0aa802a90e54832a018f61f280f290d1e86ca02ca70e940314868a41450147b01140e14830a000a7c3f901f9207c90de405e4c07901b9205c9011e04e4e01c81ec9076481b2070f60c3c043d041e0564f066402648232401903e9307a403a486d202d2701a40ea481524129002930f240724819206927e02481c49062481120212600481f8907c481e206e2705c401c4836240b10131300c40f4483a201a2786a202a2405121c880c8981220222401103e1383c201c2436120b0803098742034240a101213e01081e0907048182068260a0802090e0483020202700040ff883fc40fe037e305f801f8877c037c7817c027c403e21ef00ef181bc06bc415e039e3800f023c401e21f700f7181dc06dc416e006e3fc3ae01ae2057104b80feec02e03ce20e7103380d38e02700c710238821c07ec607b00bb101d80ed8f06d802d8826c403603d630758035886ac415600563872c032c4096208b000b187cc03cc436601663e03301d310698824c004c61e300e310d1883f7008c70e180618810c40fb837bb041803e886f402f4780f4077441ba205d001d187b403b440da035a382b40734409a208d000d181d406d4416a03aa3f06a802a88254417b802a30f2807288194434a014a380940314407ba0850005187e403e440f203723c172007221d9106c802c8c132003221e900e91c0d203bba1a9105480648c0920112200901f11f0788038886c4406203a2306880288824441c200c2383770284404221c100c118104020440bb80023c3fc01fc207e10df005f0c07c03bc20de009ddc03b813c201e10f700770c0dc035c202e01ce1fc19c03dba04e104700070c3ec01ec207610db005b0e1d60056104b08058079860e6006610d300530f076e0e308318408c010c300300fd083e806e8705d001d0876841b400b4304d000d087a803a87c0d4035420aa101500e50c194009420f2103900d90e0b2003210e908148004861e201a2105100110f0e1006108108400403f8307e003e086f002f0701e00ee0837043d801d8303600d6082b000b07e06dc1add006087d002b7602dc0f4103a086d002d070e6e066e80d043a801a8302a004a0805007907839001904348202401c418310011041080008387e003e040f021b800b8180e0036040b001303e1e800e81034086a002a0602801c8106408120022070040026e87c041e000e030d80058080c00740783400140411ba00dc1f5d8240004043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1293e4c7c4c3f46171b06598206a47930e1b0759827ac56e135c98bf1820f414360cb305b54c726123a09dd04018fa225d930b89123882d224d931eb51e708310a559308f3060d8cdc42fc53cc98fff832c418da1ec506294e32666123d709464ce4843e2530c986c5820e241931f330b754fd2618360d1b0f9982ecc17e60df310a44cd26171217010fe8820c412921777057b8d022529322b112d888526756217089f24c247417ba0ddd0bf18c94418852a4986e58306c1caa0b0d0bf14b1261d6609eb04214912617c61ebd060d87ccc2ed52049862d85e027f130d711bc44be263f460be29bc4c2dc43f4527898f9985bca77130dc10bec4ae26194a0b830b75837ac3e6609b305f98272c75620be498c4c5e4c1b8a3e898bf185e6418361f3306454ea261192089518d0832ea45130ac30f894f22616da09929644c5e241b720d1105e882f6c2f360cbb11a04fc2614b60c5a9784c2e24114a0a6505a487b2418a53309848e82f8c2fc616bd045187f641b160b8b0f99832cc7de2171b1b984d8262e660ab30f9983acc18363ef10f8d882c258131f330b994d0266b620d089204c8ac44b6228099d5882c2260133ff105c1480263e660b1a9ff8c5bac13d61f33075982c6c1c361f13045182f8a7be30d29041c4b7c62e6635f18f998fbc24be33ef10f9982fcc7562203105844fbc62dd60b829778c2e24123a0c5d0635839ac1ad61f33075982ecc2de60dcb0be587fcc1b663ab1131882c242e1233b113d84edc6194a3d7095b8cc0c4123933718b6187b0c19613d71848e820e41b160b8b0f99832cc2dd60c1b05358e0c25ce317e304ee831724ce30d1105ed82f4254e3091104644c9c619460cd29138c386c1d6609eb1a38c2bd410852471848e82fcc3fe61f33075985bac18360e6b1c1849ec616923bb185388220257630e590bcc4cec62e620881072a87f04156935b19398896c62de61ef306f987ccc1d660bb3058d827ac1a3630b09d58c2e241cd20c6905a448ac617e6080b0f9982ecc2dd60c1b064d8c2c6170620b185f185f8c1146373185c987c4a4e63091d0b7989944123a0df3101882ecc13ba0d1b0bf14e4c6171216c90f6482f94194a1f1304618d5824c6309a104404e8c6123a173306d987ccc176616eb060d835ac706317e3062e8c0c613ba0b829018c7bcc1d6609eb05c14df4611861f1293e8c3acc1cd53bd18f9983acc163609eb17e04f74669a2092e96e8c2a84110135d184f9826cc185539d18fef8365c17fe1ecf072f827fc1bee0cbf0feb8834415dd32d1862e85b0c2fc53cd1868c82464124934d18fbe836ba49a30ca505f24e3462d7208569468c32e42d720a569068c7bd46aa13f518fe287ec25ea30801068e8384c1906174106ba82cf41aa60cd905814d54649822ac118e08a5461ae61f730f9982ecc16360beb17e04994618ba3a518f99831aa54a30b831928cd3841c35225187518317278a30cc30bf14b1461a3a0c75061e8938270a30d6906d087bd42ea120518f98822327f232791050d4be46183637918f9982d2a4f230cb307554ee4616da256095c8c5db447213391849082622472308010bc48f184137226910fd0829842f020c5b15088296c2d7608c89348c5e247e222941070e826241b8e1fc70bcd8396c1976083b046482aa43da13f11840085e24622208c9065d82aec2f36085b05ed834ec13b61ed104c4824841ca131118bc482ea413521ed104c487f6c74230a5b0b9d4a8461c260b9b062d85e6c14b60dc706b38fa8270232e8106c4821e415f208709ff0c20041c3a0dc70fe385e6c1cb60dbb041d87ea45bc30a2106e84d7861c260cbb04dd85e6c1ab60d0706e382d9c112a0e1d05b68ce8255c30b6d11d04cb8616660dae9170c5ad479c309eb0759820aa69c30eb304f5493861cea0d749c70c9e04119128e18bc48384c2d7617070be38359c11920e1d0bd485fb4112a0b5304c94b5862e0e08949ab0c7ff418a525618bc48384c17b6083b0bcd8396c19760e670fe382324132617ed070e489863f4a09929e30c5e241c2621a1070e82db4474208c9065d826ec2f360d5b068382d9c112a33a186e98264a47431789070985fb42f520993044a8399c6343179b0683486864d4217889f50c387416da36a18bf68264a4d430dc70fe38209c2f360e5b06ad832ec107608870464827441b5208949050c3474144e0867056e89c8610260dbd05094ac861b8a0c529990c2e2413920dc906294b48658821f129a90c32cc171617d89c90c39ac1d661f1a9890c5e241c260cbb06dd8399c6f81262187338e8862f360dc69510c24742e66242115604f086123a0bf31260890863e6609fd1f804a0861a3a0c3d069e8284a7f830ca50bec4bf0658822dc09be0c232413263bc185788af0610ca1fa899e0cd004171123c18750822027b83085b04fd4b706123a17830421827f4538308330f894c70617120881044883a842ea2254104b482d2255831733055987ccc1d6616eb0f8d8bd0249830bf3040587ccc176616eb064d8bd0658821f1304198210a76830c590f6c4ad061712082f05a448d062eda08c89ea0c5e242ed21f6904644950614d20a910ba84a5061a76173b0bcd8296c1cce17c71320cd8041c393a41871182b7254830b8904a487c4a448308330ffe8310a58831fd304214d10613120d890f788a106176217809820c5bac3e660b2a9fc0c7ccc1b552f81865987baa6f030b91044049e062f360cba9dc0c22041ad60bb306d948e063e660c1b05f14b6062f360a5b05cd85cec2f021ef104c4486061ace360119404ba0610020c5b0b9d85e042de209889940c7f6c2d7617c71640c2f441ba21789070e82ea4145208c89040c5e6c17353f018b7585e0a5e031ec504c282f924e030801062d85cec13120d890b788b4061b6217809a80c3294187125018464821442f012901841782e24145e34009f00c23245c031f6d04c94d80660020e129300c200418b616fb06fd85e0410f20db1067c4d00611020b49055983acc3fe530018719834cc1325) (ReplayFast.packedGroup 6 0x2a55844082e8444ab17330f9987eca58ab0bf305a44d15616320cf8922ac5e2417360c5b0bcd8296c1a7616bb06c489e56105208c89dcac2e6c18b638290bcd8296c3f4e0d67184249656135a17f69ccac865418ae1eb9052b4865613720db905d74ba561ae20e7104408cf042e660e69120a48a562e660ab30f9983acc2de61ff314044a25611920ded17004825675ca08569f8ac29ac12d60d6b0659826cc1766174b0625836cc11020bb906b882812722b091d0fe7824dc131e0eaf0657828bc165e172f06c283174442b29e507348b05618d629e5120ac7ccc2e6221f8940ac7ccc17c23d24900ac3474155a0e1d184289f9619fa0afd056e4af9612460adc99f2c26b41b620d889ef2c5ccc5ff208809af2c2bd4125d25e58584825c4438929e585c4831ac1cd61f33075985bcc3fe630e49d72c26e4179d2ae5848e827f43f0522e5844a8341c3e0e179b072d8c41410760bd09872c2d247562097105844bd963e521f8c9bb2c5bcc74a221a49db2c5ad46b4a17d51dc048d9642ca1f3306b985f2c70a216b505e083a446781216585c485ccc17e60b1b05a48f71458ca32658fb982ecc17d608429632ce1443e2208809232c5d444a82089119e04c19617123c2105a4895046f4b0d730fb9882943e660bb3060182c6c17d62d209ad2c24743d6a16b5042a82f5418b921a5848e85df41afa0c5c9b52c31ac1ad61f3305d9835cc1b661751044882202694b1f1105a44929610ee171705b78d54419ad20a586b987dcc3e660bb3058d82fac74492b259ee2880242f952325874885d427a4b0d730fa84b49641920bf29a92c34741c260a6304b18264c15ba0d67052d8289a6c4b0a710584498962dea08d69d12cf71418852a2587338264a644b0bf7075883624704a3dc1059d490962f360c869c12c20041a3a0de90ff4833e27f8b1789070982324175217ed0f688264c16da0b109ee2c7f4c53812dc58bc4823241576085b04ed83942638b17310b844871616e233c09f62c375411012ec58441834e26d8b08c9052883742758b218105da8296c170d22c5868387c1c110e179b072d8356c1976083b04138b2027e8b17890ba4829441ba2083b12b08396c7a0923458f83822527a8b0e13065d826ec2f360d5b06838371c16ce0895070e830944c8b0ded04c94e9162f1209ad13c28c61419060d3b0f9d822ec5282179b072d8356c1cce0b2705338a6124f0b0c83065d826ec2f360d5b06e38249c3f4e0b67070e8a6163dfa308498c2c362413120eb119024ba1615ea1ed513828210a750b2c85044a881e43e0a0a2304094b2161c260c25047c8264c14c608129842c384c14260c13052985b4c132527058b7587ccc14560b2b053a85dd27a0b1f070612822526a0b0eb31282c386c17c5390586c48e84443013105840085e2417360cbb1b02c5e04102208c89d02c33543e812a058b6183172640b0cf10464488161d66082b045a4b01641b2091c9a02c3584125d24058756832b4147d280585c4825a414d20b489ffcca50413112ff9848e8362c18d60c5d05fe8ee24107123f9848e827f417052df985848fe24110125f9868d82ecc1be529f986b68232263f322e10621487e62de617089f7ccfe0418352ef98bb68ee426df3080107338359c2f360a5b05ed8316c17a234f9850885e0249f30b8918dc835947b723d7905808338415c20a971dbccc3243e660c1b1c6448de64c4209929ebcceac417e61ff3040587ccc1d660bb30b758306c1cd60c9b05f185f8c56e2091d05c1827f417261f1304518e1e6145e0c5c943cc387460f30bed0464481e62f120e1306d282e941192099304dd8cee61ab60b6691dcc5e6c1ccd3db9848e85ba43dd21ee71d588d4842fe531b9848e89ae41c020c9d04ce897a24d73091d159c8dce469722d390b8e82a745d3134b985c48338415c20a9706008caa44bd22a5119844dce6123a09fd06f38b4e25673091d0480822741d3a22e8969cc2e246b620b090b848876416620ac90b648caa45d323609044085f043f8209c112248228c67b220390f998362c6fb21fd8901cc306c2fc60b9318344df6619160b1b0bcc8300c3e2533d99f7882e0c3e661eeb06c5832cc3fb2170b070c8cb6243b32f991bac8936473d22b890f8989ba4793132d9864585e643eb20b8317c08262a49b3318918048b7c468520880906cc3174170620c906354dd666392295904298396457620c8b0f9987d2c183617c504bc85f8a52b30b89048e8e7a46f321f3305f98322c1b160c6b04cd82d242f320c5d0452834a416520c03061c87c4c2d7a0cd297ccc8e646d31379985658306c17ca17e306528dcc24733091d134c87ccc183617e304ee8ba646c1233091f4cc270411012e99938c885a26d3335f1134cc2e2417e60d8b05a4822947be13c998bf18306c14360e1b0f99832cc1d660bf3074d87b2c5e120be4938cc24741c020901130c827f41a260b830b75827ac3e660eb30ff587bcc1c360b091fc482f8a4c33091d062e8d6c418d60a6b058487ccc196617c105b8835c413820c1b05c58206c6a022f8893f4c5f8c18360a1b0f99832cc16360e9b062987c4a4bd3098f11744e7a617120b1b064d87ccc17660acb04058e1a24dd30cc30bc982b0c54d20cb09174c2e24123a316905808338415c20a970424831746b623b710635839ac2e121f330759823cc18361f1b0bf187c4c19860ac306584c5a6145e2169848e822042e663a310f99827f47de12a6985c4823cc19e61f33065982fcc2d96386985a48229417c930698b7985fac2e121731059887f0a4f530b8904f582fac1d660bb30f7987dcc2e120ac90fa84e6a65442088094d4c24741d2a099506af85fd416ae099104218c1042ee932a9848e82c742e3a1f1d044e83274669227311d1882c242e122c2905c48300416e20d711a1485b244c5217e3060d8286c1c361f33065983acc16360e9b0f658e4c24c53091d04618277447922b8913e482f8a58530de704404d0a618020a7117644e0a617360c5b0bcd8296c1b8e0d6713204df264012)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91d0f8982c6c3e360c9b0f9983acc176616f30525833ac15660e6b0405831741c5e0d8f059783a8c2e5e0e2d1041835e42eca3ef11841c2b1414052083840082e242f120d31059882204169208c10494829c416120ca116e8898c410ae092f0bfa8cc7465021781052d87d541a8e3ac506c6835b4149a08c9070e8e00e74420cba9401c37e4145e2dbd10668edb43e260b1b0f998306c2fc60be304d18d5f25bfb3a7d15de828bc61fa17e3060d87ccc2e660b4b063582c6c64da3cfd053282f1457993cfd848e8edf413460aa3062e88db43e2530fd95be82f8c18361f330b9982d2c76fb3e7d06824adf613460aa31abe87c4c19862e7c9abec24743e360eb30735831742d862e7c9f3ec35c411012e7d85978d9f61cda0d2e933ec2e4c17053a7d85dc87e2c10960c4b0f9983acc13660c1b0f8d825ac2fc60be313de87c4c15462bbc93dec230c477a2bbd8fe7831142f9d23bd848e8268c70f12dbd85c48f274756234bd053c831e42d8a17e305a48306c1a361f3305d987e2c1be617b9073882422697b0b89048e8ab7453ba0aa31b4e87c9417c61f33050d8386c1236173305a5832cc1d6609b305828392c3d9608730615839c41ae2177105f282d24455a0cb9055c85ae419920b31065087de413860881064a82a541d2a094f046f82b7c16ae0e6f0bd782e841c5a08b5067a8d4747a3929dd850f85ee43f160c4b0f99826cc1836096b10764ab7661ba17b90fc58212c3e660eb3060d87c6c451217e2986ec2e24123a369d0f9982d2c18d60b1b0f8982b0c2fc60a1b070d8246c1a360cb30759826cc17660cf3072585eac1d361ecb0439830ac1be61f79059887cc41692172507388bc04160a0b090b5c8268c6b3a0a95074a82404174208b507418f3226b3b091d062e87ff47991299d8716824b4147d219d87098399c2ece3c2c9b4ec5bcc183617e305f1839e4100a09089e4ec2fcc3fe6080b0f9983acc17660c1b04258326c2fc60be30bdc82b0c7b992b1d86b68d472663b36b505f68e0a27a3b32811f848ecb26a3b096d12b049476123a1ff3040583acc17660e6b064d8d8766fa20c5c930ec247418360a1b0f99832cc18d60e4b062e87b0c16f1381d85c48247417c60c1b050d8346c3e660cb305d985ccc17e60c6b0bb58392c1be60b7906bc87b0c16620c5d05a48220414e21ebd0f6082c2255db0b89046987d4c17ca16c505a48220414e20b090660832a241db091d0bf182f8c3d8608a3062e4edb63e4a0aa311c08af3246db0b89046187ff42fc635c913f48286c3f5a1ec906598fd2417962631062a4e9b63d8609a3062e4c9b617120bf305a58ff541691346d870985c1c1ace342d044a4c1b61af20b3105a44feb613260865044a4deb671c20d0693d6caab417e53bad85f18aeb664a2084299d6c5ce41272087d04414b6b62de62a490b84496b62f1235e1046485e9455c22ef49f56c20041ba20bd106288d3e2755b0b1b1556c8324108532ad90a682c6a455b0b89060d8fd243e660b31162a4e2b63e260b1b0b8d87ccc19660acb066583a9417c93b2d84008374474ea0c510bc04f4b62f4a0a51044a8abd41ba1392d85f98202c3e660bb3060d8326c2fc60be306618b0b2545b0be505f18234c1d493c2d85e98264a585b0ca30f894d0b61c4a09929216c5bac18360c4305c985f8a405b0d6717004ff362f120b9b0bcd8341c779b0e29044a4af3616960b1b07028f73615461f1296e6c38a42f1135cd84008384c165a36b50bc082ac41b120d3b14a087db42f360ded15124cb362f121fdb0b5d8db12599b0a5104644d33610020c5b0b9d85e041b620c889066c2b0c7c9a17e3050d832cc1c953b4d840085e241ba20bd10628829446c09354d84008374417a20921052085e02429b1f3305254f9363f0a0ac30f6282de24c9b0d1105e84e9361002098906c4823c45a013c4d8bc48384c1d52086504c4834ec2f360e671fc6c25b413252f8d8b8982a5c2eee3e8d11fc4ae361086338d84f58d2341d660ca312824d63618360e1b048d87ccc1d6609b317064fa362dd609eb05f587ccc1d660bb30b9982fcc10561f7315064d2362dd609eb0f9983acc16360e1b1e2887c4a5e1b0b1b0f8d87ccc1d6617cb05598f832461b0a190fbc4f4363daa300d1a384d43618d60d6b0f9982ecc2f960db31f06c8f0476c92e0d8b9982fcc16e60c2b1506c2204478228050b5a82f042ea1340d860d8ef441c35380d85c28368c17c5300d9102827aa401b080106e882f6c2f360b9b06dd85e0411e21fa891faca0847beb172310504b7d63f9a24a49afac5e2451c20a5b0b9d8262413520ea9177ac3874112a082706ad8221a55eb1f07072d820ea45eb0daf0fc285f3a59eb09a9070e4d3d61a3a0bb505de831d251eb0a3f0f66838fa41eb36091d184fdd62f120e6705b385e6c1ab60d3b04dd8232415620c1d06c44d5d62f120d1d07098320c11260a290bb682b643db22675859e8340a74eb0c1105e84a9d610020ead06c4826241c3a0b410ff882534176928758709832ec1576179b042d8341c1b8e0907044a838741ba60c649edac36e41b9d2db58bc482e6c18b6179b052d82f6c2d760bd10708823226d6b178907098316c70520a5b06f68f2d62d760d671f004d2d67ba2355104974e2d61b720856945ac2e242e8a0e5f061982f925e6b177106d182c244bf20be2959ac2ecc1a3533358b6685cba466b0879067c4f4d61a76173b045d85e6c14b60d5b06138399c2f8e0a67100a4d8d61712173305f98a8d6694a0880991ac361c170e17870bcd8296c1cb60c27073385f1c18ce20149feac39c42e4a0a049beac2204678228150b994af563ea20be1123248f563e363dc49eeac2474197a0a989aeac35cc2ee61f3304d982c6c13963dc505f24bb561966088a9b6acab04110126d5868e8256c772a0d5b057e833f41c4e0adc9a6ac20042f120d1d0709837a43fd20bf704d68c89411920cbb055d826ec2f36085b06ad834ec3df60dc7071d82d9c13120af9070e87fc4144626449d2ac2b041101) (ReplayFast.packedGroup 6 0x8470f83839d4112a22db06ba839b43f2a0d551028828fa45b70d1104888249259b70d1d04f38245c1a2e0b170bf38836e48560d11052d82f44144e0bdb0bed82b742f36085b06aa87e1c108e24e09cadc384c53863da310358e5ac48d6225b057a8264c7c3617531be44896e48d60af51f0d87ccc2e660bf3050582c6c1336260b0f898286c1c36091b068d832cc1d6609b305d98302c2f560aeb0f65827ac10e60df305c18846c55360b6d058b4aa6e17122b2b1d588bc6c14061ec31c5582f942d8a0b490f768abb419a52f1b85c487ffc158a0be50f928e2ac154a17b904e182d2410da0b3105e4825641af1211b900d82e227c370b890fd985bcc15960ceb0b758306c170617e305f187b0c14060ac506f38efac40371fd1041882804106e0ba106844efae1712091d15958c3ac3e26171b0f8d8226c19362ea3065983acc13660bb30b95839ac1a56080b062e829d475620abd05f28e2b411521729047a4c3ae41da08d3073582f941d661ff31d584edae16123bb111564cdae1b8e1fc70bcd8396c1976083b1da64e5ae2f120e6706b382d9c2f360a5b06ad82f6c18b609bb06e882f4414a208c904888a1aa48d72aad15d68982a50d7174f0faf8ed3240d7080f0ff382cdc495623ab04e182dbc1cda0d6e91d5c384c2fc60c1b070d87ccc1d660bf3058d87b2c75621f130ba98e2ac13260be5073382b142f360d6f1a55c99c4175d24ab85b6835ba71570b89053287c94154a2d4a9f95c5e241c261f6d05a98f4b411912b2b870782fdc101e352b0f99884aa6a570c1b0bf18270c161e0e6d0687484ae1c260b1b0f8985d4c1a1e242b052d8316c7d5a0bdb0bcd8399c7911242b8fed8cb3412220bd09815cd6c441ea3ecb1de585fdc126e394a9de5c2e24123a0ce105708fd2c3e660c1b0bf187b0c66120c5d1db88a3227d971ec5056185f8c18360a1b070d87ccc19660eb305f987e2c1c961ecb15058379c769617f69fa5c362c16361f130652820e276970b891d5882f94164a08a516a5c5ee416920b310bbc4e52e123a24f913c582c743d8624710bf18eac418360e1b0f9983acc16361ecb04f587c4c17060ca518e482f947ae216c50bc88bb224f172b0b05f18982c3e661fb30565833ac2dd60b83048e8280c158a2f0b0f8985c6c3e360c9b065983acc1766172b07358202c18ba3ab1055e8e7a46dc60b310560824225e170ca5045182f9448e23ab09585c306c14360e1b0f99832cc1d660bf3058d82bac3d9609eb1d5887c4c43a60b829305c31ac163632c29505c2e243fa20c310bbc4f02e10760dd09605c386c1d660d0b0f658bfca5017179b0663823b240170c270bcd8249a5fe70b890fff87d1418920e4905b48a2d247e70b89046285ee25be70c0d06264d7ce43460a2f10f94e7ce563a3d1c94f9c7f1c1c3931f3977c8fab243e7091d1dd985f8c18360a1b070d8346c3e660cb3075982ecc2e660bf30fc58392c13d60df311b982a5c2eee0a9d11fc8eac419723c9291b9c91cc4ce63e731cb98379c52e53973865c8a98a52e72a63169c85b0411013e7385c487f44106209089339c7d9478e62653045b831142e6d3c738bdc8eac416f22bb29239c24dc60e61f1916144c1ce5f660cb90f728f24a5f670de71d588fccc79253bb39b498e6ca57670c1706228205a47670e1d1ed9c2fb451292db3848e831ac1636361c9cd9cb0cc1bce2bbd049b832bc123a34b31d5882fcc3e660c1b05f185af41546251c9a59c24744a6616bd060282a8c5e663f338b8c885a25e67091d14898230c13ba1f1312f885c6c2d820cb3044582a624a670be3060d8386c3e660eb30b9987e2c16960b1b04f582ee45dc61f25133e87c4a5867091d056187b0c195e3da31d298b34c5da616bd180482f8c18360a1b070d8a98c3e660cb3075982c6c15d61ecb0f898874e194a308305f24bb4e123a0c5d0535832cc11160c99074c85b044e312cd3848e835943eca265312a987ccc18360be30b5e8317414d60e6b065983acc11161ff3074c830047561255385c482fcc3e163ab1067082b84180230c9044c4994e4b260b889d29c2e24123a2ea30f8987c9415460be3060d8286c1c361f33065983acc17e60c6b04c582bac3d960c5d18048c20c17ca299312c9c7f4418620d7894c9c2e24756208e105708356414053693865c87b9412ca1765049b832bc41253c93860d8346c3e660bb30f85837cc70c60a989049c247444260ac304618379c577a291305f18306c3e6617330635831743e3208809489c24742d7a0c05062e831ac14d61f33065985bcc111623e29109cf38c1bce2bbd048e8b78c3e260b1b0b8d87ccc196616f3060d8222c17c616bd060288f8e153216c105844b78e15460be3060d87ccc2e661f8b05a582ee45dc73e7d04824db8e1712088105d0833842dc20af50bba4f38e13862b630f898ed8c15460be3068d82ecc1be629630ffc839e412113b6390b18247256c7091d0b8d8ba8c19662a63044582f8c2d7a0c9894b1c247460c62163953182f8c41da16bd05358bb5419312a63860d8346c3e660bb30f85837cc113238638b6085f0416113063855182f8c1836261d0f9987c642e6608810b8b839b4162d3da385258392c3e660cb3063582c6c143632c290d1c24dc1bce34a29751c247416361f1b0f9983acc18360e6b0bf18e9b417c534a386578b7f450060a2f12918eac417e61ff304058f2743e660eb305d98833418360e6b064d8cb0a4a470b8911e185f8c18360a1b068d87ccc19660bb30b9982fcc14161f8b058d8392c1be617b9106682de43e260a650b6282d2411020a710584833043dda0ca891e1c7d0c13860ac30f6188b0c2f7229c38fc58212c18961f330759826cc18361f1b04b58cb0e41da1f129161c2e246a860be3060d8346c3e660bb305f982c6c13360df30f898e07414ca16c504bc8334c16920b2904844d50e123a2b8306518228c18ba0c6b0735835ac3e660eb305d985bcc14960ceb0b7587fcc1b660e2f06c782cbc2e5e0e2d1041835e42eca0ac5050182e0a5707))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd2d06b182332635f1789068e8bcbc1cba0d5d041f82ccc135a218111628e41414b608950b9d826241d523f2f13c2823227e5f08290bc44bcbe2f12262f053782ccc135a218111628e41414b60895062d85cec1312354d075482f6c2f360cbb13ca498be100217891de78d8041cce0d6705b385e6c14b60d5b05ed8316c13760dd105e88e9d41c2225009de7ceb3c1c220bd105ed85f6c2f36085b04bd8399c2ef61f270fb68384c569e0993062c8d5d2759f08010bc48c13c135a364f1ea78374417a23a7506888bd3c112a22f706834bd3e2f120da904648a02c19752b4f87098821c44c238f69ea7c5e241c260bdb041d85e6c1cb60cbb073387c1c7f5a08c89b27ce93c177d264f997b8f432749f0d11048182f4417b617db11bb85e6c10b6097b0bbd8ed02609f178910c08e4146bea0a5b04648b6d42e760cbb04c48f63e2f360bdb1aa64d63e1c2a0daf1c07834b443022a17198e8296c1476173b04a385d1c6e1e348f0707828345a1d348f840085e24720a220f0fe483a043f5e1fc504384dc3e10020a8105c782fdc144a1fc504388e4125a1f080107098883c3fee0e2505128264c4ac20c6306f68374474ea1f4d049085e02441f17891c82826243f9226f71aa64e03e100217890bfb826b4430222c5150b8e41414b61fc9051d824ec2e76086704c489bdc1ba20bd105548248414821ff11d42821c24def0e1305a98958255ef378117424cbde564a08b4917bc5e6c79ef0b9b065d8940269ef3aad0f89493de575a17e29c7bcf4b4112a22e50f83831441cb63c0a9bbbc21643ef608a719d64adde1b8e208119b548dde1c4a3d2d16da8ae5a6aef218111628a85c14b60c5b0b7d837ec150e098705c38251c1a8e0a2706938219c50ee0d8f19b588054125d28778bc48384c4eae223704c987e94112a36b718db82f1c3f8e085b072d8301c10760925061482f42636f1789070e838a42fda2f969b5bc20042f120d1d07098fd14104a08c912b0832ec15763d4505e885e6c10b60e0d056d8331c1b8e08fb070e8274c726e08ed1f5682fa42fd20d389c9bc20041a3a0e6d058882a041482094106c682c8c15ba34f5061f488de10020e1306c982db41b1e096d05a98fcac14a61f6d044a832ec134a179b043c82b6c17b60bd105888290412820e410f7c8e4146dae3f97055c8eb5a6daf0e7d063a8f74275af17cf06d783abc18660a2f1c6b8267c3f7e395a9c6bc270c2fc60e1b0759827ac47f2082f1cad49d5e14b2335704b68de5a66af0e1304c98ba5c3f4a090d044a87f14724e0a3707278cc5c3f1d2e578400834741906081507198d80412ce2087042d82fa42fd20b5d047d8329c5d8920578b918204a7f2f379706e74be5e504e08c89bcbcba5c572e3d9705a74ae5e765a0bdb13c08fcaa7b2f0801068e8320c1502095d05ae85bf418ea0b6d0b6a4ba5e1a3a0e1306418264c7a2e1fa5044a828944ac20dd105e88ecb474ea0c5106888257416ba0b4f0b6a85bf4166a17b4998bcaa1c1b1e38169e8bc5e241c2609930fd2837b4112a0e1d05128371c4ac2179b06e8832ec59992a17873382d9c2f360d5b05ed8371c13762c809c0bc821c6c02392712028a6744d8e2f8712e38f59c63ce39e71af3832fc115a0a3e9af3c7cb4155a0c7e9cf3c338c18663ee698f3c21fc3e5a1f3e9f73c8e9c18360a1b068d87ccc19660bb30b9982fcc14161f8b05a5822ac1b560c6b0bb58392c1be63ab106068db1c4c0e09650bb28d59a7acf090f0f9682c3a6acf0b891db58ce9c15862fa71e498d19c1b4617b90bbc82cc41812088105a48330458cf0aed06544d19e7f4e17b90bbc8302411021ec106264fe9e2ee20b0497d3c3a8c106a1ebd062685dc454c533a795638ff1a474f29c70635829ac1cd6096b0f99832cc1d6609b305858292c15e60bab06cd87c6c18960cab159387c4c181a0ced06518334c2f1a084d053287c94154a1fc110a387dc2564f0ac30bf18378c16fa0da30bdc828647c9939278bc48384c430222c51bc38296c13260c5b0fd28cdac112a0e1d071485fb44ac208c91d968a09e197609250bcd8201a7f8f299d17c389b1c3e260b1b0f8d87ccc1d660c1b07358a71c4b8f08df0f968357a538f091d1b6385f8c17c61ec311284db1e4d0e091c9363c7efc3e5a0b3e9563c24741c260d130ba98264c7d0e378714ce8be1c19460ced10a38306c3e660bf30fc5822ac1b560c6b04cd8303419a6178d1c55820d43d860c5c90a3cba1c18d60a6b0735825ac3e660cb30759826cc16160acb06cd87fcc3e360c4b06698eac412ca298697c3ca21c1c7d37879f95825b419760c6f0bcd82f6c7a393d878551839c41bc60909073c82412530f26071e8382df414313e8784b68237a5d0f091d107689a1e16fa097d062e4aa1e13ce0d170b8b85f9c410e1f2d1b008e7ca710f3e73041b4a21e533a1f2d0bdf4821e1cce0d6705b385e6c14b60d5b05ed8316c13763b4c9e83c2e2417ca21070f8987c94154a17b918364841e15863e4d06f185fe42f71260798158e56c12260d930f6282b0c2fc60c1b050d8386c1a361f33065983acc1766173305f98322c11960c6b05398262c1c960bcb075583a6c3d9609eb06f98a82c171217891e3d8203c3fce0d6f0fcc8eac476d60be513188349412de2a7b05d78344417a20bdb041d85e6c1cb60cbb073387c1c6c0208950512823244ac20929049682d241d4a176f05988e9ee2ee20908953dc300c2eb233210bf04f1ee123a0d1d042182e0c15ea17fd060187e4c3ffa0c5d0f9e8b36c6b760e0f05fb8243c3fee20db06874d6ee75620be506928e0ec61762b3b1b008399c1ace0b670bcd8296c1ab60bdb062d826ec17a2286b1da683444171d30bb840083474172a179505af8337c3e5a3ac4959dc34741906263b12158c0ec14b6095d05a78233c170e0d270b7e825543e5a0c74931dc5d3c187e086f055f87cb4458a3d1d044a828946a39383b8f98829541119303b868e890ac14b60c5b05138fab415ba0bdb0bed820ec2f36085b072d87e1c180e) (ReplayFast.packedGroup 6 0xb4707338264c2e5e606106f685e043e9a0bb105065e5862e5e09f10fe75a5861c260d89069d85cec2f360a5b05cd829ec17f60b47073385c1ce182099326308255c15ae0ba504f8837b4c0c20a8510ce836641c727380a630c20042f1228050b9787f3c13e2606105d285e04112a0e292ca0581861bda0a3506665fe8610020e13070f838fc13e20989069d85e6c17f60e8705a38399c13260ded05d283334150a08a1069a5b686b8422ac1295097a84b34266a0a2d0c296c18b6354cacd0ce5fc3e7a17a3351093884131260210b975fa863ffe08aeaf50c5aec14b646a13cc05da861b12602104c459a86d5420d88a350c7cf472fd7aa185d8836c42e456aa1848e938843e7a297ea950c2004123a397f0f9e82af4f30208432a008296c3fb616bb0b8385b1cd4424e2106c482624964277210bc085bc41c3e0c1735905dc862f120ab10464833c41c3e0c171f465ac86478216b4a590c20042f121fff3a9085e04156271210464833c4163d7521840085e24124208f10b788232412ae17c90b685c4862f1251c105588232451c20cf105fa8255a9c430d1d069d822ec2f360d5b06138299c93016a21868e82e6c12b6179b06ad87e9c1c4e4980ae10c7ffcc1826cc1052d85aec2e0e16c73ce08362413125fc1064b99f02a0430cf13ea058086100217890f7898d02bf8308010bc49f30413ea51c123e059f06b78236d4a3e0c5e0411e22794ade0c20042f1208c10bc082ac411920cf1057882474108616eb0f99831ac18ba48c10fe75e706117646c106ad833f414ce0c12a8e0c5e241c260d8904c482ec4156208c9075482254cd830b53047651b061a3a0d3b045d85e6c1ab60c27053382b7415fa0c12be60c5e247a6a6b80b660c34741736095b0bcd8356c3f4e0e2713f28304ad1830ba31cbf523062f46172eb860c5fd4430150c186fa89932c18308673cc0833f418255f41840085e241cce0d6705b385e6c14b60d5b069d8316c13760d8904c498d062f020af13ea0c2ac411915d4185c487b145e020dc30bfc85c942ef27941845882d22b2830d1d06c4834ec2f360c2707339990415ba36010b888235416a20de11e3f599062f120cbb183c8c482b4830c910bba5a9061346397ea520c5e2417360c5b0bcd8296c1a7616bb06c48262413620af10464591061d0a0b4505228251472fe08430b75827ac3e660eb3058d8386c1b5e09a3045185f8c451216eea3c0c3a8c19467280adc0c7bc42f016b8186c4820a451c173818bc48384c2d7617bb0b838359c13261fa506f68ef04112a2dcd04645e6061a3a0a2704339260615ba0c13051e8204ac303179b0613506061002095505d882ed43e421780bb40c5c141cca0d04b340c5e6c1a75468186d0835a41c115a818ba987c4ad5030de7214052a063e665b00b940cbdfc79fd5281aa008ab04a1014281848e9020413fa0dfd04ff85e0c186616eb04f587ccc1d661733041598204a1033ec50b5a5820645fe2e7ea040c36bc1866510126809ac0413aa08430b7587ccc5cfe5b018515829d2d603091d2a008ab04108616eb0f99831ac18ba0ddd197f53406d8027501b28095406a80216b4b280de4043faa36d4bc80c247418ba0d6b05d9836cc7d895101ab008310c2dd61f3305159c8049c0322ff053a8b9faac031733055987ccc1d6616eb11ea8310a940309d5062e5c80618660c4318fc85bac3e6617331f625b006123a0ddd0f5a950062f96082b0f9983acc163609eb17a052006123a0c3312ff82c74123a08430f75827ac19660eb305e5820ac1c360be3055e83954116925ff848e8a5fc123a3e49177f8277449ed2eff86218b7c413d60eb304158cbfe116a22ff8f608220279ff091d0f89890b43e660c6b16d9831742fc6325111204bdfe123a0b1b0f8d87ccc1d6616eb060d839ac5ce20c429abfcca04742209889cbfc247452ff0c5d1556831aa42ff08811f3fcaab42e652e7f842185bac3e661733059582204198217749e3fc20041a3a0d89069d82cec2e76179b042d8296c17360c270bad8301c2e0e1781056e8225479a21f409adfc5fdc108a0dae9cdfcfa34108529bf9ff88210a637f3c4d0bd2833ba7d7f0c830736820326d7f17891d9f82324197609bb0bcd8356c1b8e0b67185f83872717f08ab06d58b7ca617f2f1f0709482fe1a3a353f07094bcfe2f121fa71c9f8e382767f0801062d85cec13120d8904788a1026a7f0b430ba18204a727f178904338299c14b60d5b0be3822ec1c3a09a904c44a8fe10021789068e8384c51c20a5b051d85cec1cf609a7043388fd413120d890478826a419e20aa90438838741a820dc705e385e6c10b6097b0fbd8399c2ef609930b6c8316459be32df84098304c147a1722966fc384c10c60ad305cc87ce251bf08e304094c37e10520d88906fc28a42f113f5f93af8bd7e1b5e0b450bfb49d7e1a3a0e131f2f88e7c16861743054785ffc166609ad19408204c14b608669f2fc5e241a3a175d0fae837fc191e0b3304d68ca0414b60c5b0b9d826241b12354d1f9782f6c1076179b072d832ec3f8e2cf5046448e7e2f120e1315378ddbc563e0e0f041f8337c166636ef10c08a85c720a0a5b04d885cec10ce351d04c483744155208c9065d85e6c1b8e0e1d178fc25b4131a09930b698204a563f3a1f05998d8041d1e0c7f07338359c195a179b052d8e41417b60d3b062d8d53413113a1f9ff783a3c14de0c7f065688604720a0a5b1f978316c2e76220f18274ffbe6dde2181052d8316c2e7639ef0ffb831bc720a098904d88d4746a9939ef98f78883c2fed31ef9d778fcbc720a0d6d05874dbbe115a09ad05874ebbe2f122f6f0587822b46a3a22c51e8e83744112a0da904648a1d412da207897b7c26b4609d376f8bc48347412ba0b5d04e78233c17ee0b33065688604720a0a5b04d885cec6a3a278504c48374474df0aa904644a9be10020d1d04868d63c6b5e0a8104c08257416ba09cf05fb82ccc135a21811c828296c7e5e0a3b04388d7d4748a34d49ad7cc6bc2fed25af8f6a8993a735f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69890558836241a76173b0bcd8296c3db61fdb28a49af4419ea0a2906b685db49b1245893ec49c12419724bf11ce898e2497122df5061f545263ffe0cff0b7f8325c1aee0acf0bcf87b7c1a7e40490fb7519261c2609930fb69fa82d4930989069d85cec2f360a5b072382d1c2e0e08953f509a124a7e20e1306e987d341ada0a0cb424c384c3da62e00b824c2dbc12de1fcd057750126197220d10f6b8204497e14f89873397d042f361ef123c4c34ec13117b8984ea82dd2b7131755056e5ae262fea0856a5c4c237c3f9a0d5ea9c4d9624125d63898fa787f341a9d7d8985ff821fc3f9a1f3ea6c4c397c133e1fcd054f596263f9a0b2ea2c4c27fc167e1fcd0fdf5a6261c261ed320c45c62610020d0716c085c1a8313080107099ec2413120d3b0b9d85e6c14b60b9b072382d1c3fb61707052385e04112a1fa506e987d34199a0a0d0590828d41ada1fff0641833fc2dfe0c9706bb82b3c2f3e1edf0fb7834fc197220d10f6b85b441ba209110ffa5ec26100217890f7885e04173653098bcd834ec61bd430986138289c1c4e179b052d8356c1a7616bb04ad9da82f2130e130b9d9388414b61ed316b0544261a3a0e130f698374c9c420c1305de83332ec1317ef0b6682fbacc13172504825182610fe16cd04bf56826133e16cd06cf5282619ae16cd056b548261abe08df0b6682b7af81377b12e04dfa8410026df1064082ac41b120d3b0b9d85e6c14b61edb073387f6c2e0e0a47044a9af44a7e24ff18bc49d5c410c61fa53ce0828a42eda73f125f8c39442da173f1864182032a7e32e01070958fc61a3a0963060985ef419096df18bc48384cfae242f104499d5c410c67c512f68822541d620ba50fd2836241a760b3b0bcd8216c12f60afb063d85dec13f61f27062c821e41452176d2f588d15285e30e1326788ba0414b6202ca678dc3c43eda64f0aa78c9c841a3964f187099e9c4132609b1073399a041b1170f1870983ac41b120d3b059d85e6c10b60afb0733827ec10f20993051185be2b6e3179b21e85adc61cc6093504665cdc6123a0b9d059f8be3413ad7d71868e82974eae21f6d36385d5c62f120e1329a887b4cdba20894acb8d7744112a6bd13ee85c5c610021fa704338299c2f360a5b06ad82e6c3fb608bb0bc08ce442da17a71868e8384c13266c7107338359c14ba179b052d82a9c7be96c7184008384c13260e6704b38359c2f36085b052d834ec174e0c5b17409e60413125b8104715bec610460afd05095dec63ffe3f2f06c4834ec2e76179b052d8399c2e0e08953cd8976c4db6208aeaed8c7b3cca616db185c28384c3eda099305d287f3a8b6317f504975e6c6131e653123589fa8293630e130fd28269413260879052985be2bd630d1d07098320c3db20ad904a9899d28d636bd1067a92ac419726630a558c2474d9620a95074a8227c13be0bdf37185b2c6123a54b10521893daa96344b10bb683a7a89630b89048e90cc41bfa0a970bbb88fe4d50216eb05f582cfc3e660bb3386085ccc17e60b2b0fb98275c16922805074885dd445fe1750a198c24741c261f6d04c985d4ce5020b1d2e18594c63ffe0df7072f82ffc3dfe1fdf35e8833d4cea20e13065c9d0c415dd6e318baf827d4ec630d5f2b18d500411696631870987db42eda09930fd2835ba946317e305f187b0cdca1623184e185f8c7f221f0cae18c24dcdca23baca618daa04187d74318fd28b802a8630b850fc29cb844e020deeac18ca6fc72fd68318bc48384c1c52082906b687db4112a4d510b918264c16320ba5119a59f46100216f10b9082ce418c96bd18709834ec5282179b06e990f461cce2e00bee8cc37c2f115dd18bc49b7462e0e0a5b0b9d8c37aaba3080116e68a3845e7e0a5b051d85cec95a20d892ca8832046d7e0870af68c5e2410520d6d06c482cec1176085b06ad83a9c14ce2056a568c20041a3a0e13062d85cec134e08673cc085e041b120813052e8394cf54178d18bc493d4414b6173b1d9f826241d52089505838216c158e08eca7a8c384c2e0e0d671fd659d4695c209f505df5ed462f1208290bb6836249aa2086ea9a8c5e249c4230dea1a8c5e2414ce5d5186ad822ec61bd4d518bc482cec10b6177b051487b62f2a31fad0629565462f120d89047c8204c3f4e179b20a8c2e6c19763a4d04645b9463e4664411d5682abccf2166518bc4826241a76179b065d8391c168e08c9050682fb43e997c51840085e241a0e0b070b8385e6c10b60a5b05cd832ec1d4e173b043383624131208133d5085e0411e208c90758826c42e456791b0f0820541c2a09af39c85ae461b12591104c45ce4655821f2f0400834743ffe519105f487fa42d9e0b331b008273c12ce6a41042d8213c2ff60884a8c8c5e24123a49113f5082ccc6c020e6706b382d9c2f360a5b06ad834ec16f60c5b04dd8362413120d31301096444ca220d7f0f8f8365cd18217a30f8982efc18ba0c6b073587ccc1d660a4b056585bac3fe60c430bfe82e4c10a60c03053794c44103e4b119d2683ac41191531184c287de42ef208190bfc8276417ca0d11140287f5aca236a411cbf83a8c1a3d59118bc4940845d0149118fff9a844115e0b331b0083ab4143a0d97065f8210c11023e8d046087f5c6df20bbeb508c247419c66a411cbf82af41d4608a30421950042dd61f3305159ef846c020ead0596832b4143a0e6704b38359c1a3e17bf0bcd8216c14b6348d05ed85fec18b653e0bdf0c7ffc192e0a7f0b969bb841a7d53e1917a8379cabc20a851a6696784133234b505e755786100216f106788fdd42f0159e1840082a14699a0d2106e88215ac3c309af337087ffc9dc208aeb770d38042d694ee18756826b4adc36a81049759b863e5e0d8f36d09fa84c5c2397ea570daa04197d72e1b5408387aa5c33a21070e58b86123a1f3d055e8210c2dd60beb0f9982ecc17e60b2b0fb99c38481c209a306d75c38617120ce10b7085dd281c36a8106d7820041c260ea3045187c4c1b267fa134b09e58413120d3b0bcd82e6c1c8e) (ReplayFast.packedGroup 6 0x71f9848e820bca1f26329267c82a541d2a09df06af8237c15be08b519c685f2c18560c430f99826cc1636091b0bf182f8c17262c2ca67cdbca4986278f939b891e04775978f985fa8a3846afe39051dc891682a1f308010bc482474b2f2179b069d8362413120d31057887bc4119216bb052d8316c2f020db12abc82a541b2a0d5f046f827bc3f9a6230aabcd4e24d5020def059f902a2b2f31789065d836ec94f208c8a8bcc33943f0a0b8504c7820bc145e1789303c8296c2d7617bb0464929e4c65256e0a53cc20041a3a0af105f682624cca20d3b0bcd83a1c1c8e0b4706d3828342e9a0c7d383c82c841a6970798fd48ef04b0b1607984008316c2e760d8904c496ee4c6521ef104f885e041b6216eeaddcdaa04a8616bb98bc485fd4e18239051abf8296c18b6173b1aa68883c17b635f51c70596e68f020be2a2dcc3abcb37179b9b49c96e02b37308010bc4834741c26763914708296c18b60a3b049d85cec150e098705c38289c1b12098906389f4e4aa723b911aa69a4e45d0217810438823c43de21f210464821d4176a09bb1af0838f41ab60c25056e82d9c13261f3d1c688263c2ea64739339cc5bd410ad473986d7830ccb472463931ec9a8e4e5025439059750ce63d9a338cbe9cc2004176217810f9083a3417695539b49c994e610020d1d0bc087c84fc516939840083204168234f505da82cd415e209f130108e00c54e9763984fa834baac731f1305518278a8c730b850fe75e8e618660daead1cd7f6411bd6a39873f88fe42e3e662904f58368c6a097c39a0a885e22b873178906788269475117439ae2c832eaa8731ecd0b97590e6100217890464832ec1576179b042d830ec1c760871064087fc2bfb3091d074a8365415be0a1f0f668368c701a3ef906265af661a3a1f3905e9829f4173163d985c487d14118a0e5f06cf8307c18660da30421824146f2216eaacecd1b641c2569d98bc48384cf5b27e59382c82324197609bb0bcd8356c1a0e0b67044a91b663f4a3f8cbd6cc5e24c9b20ea90554989641a3a0e13064182254f1a20d07044985e6c12f63776b26cc20042f120d1d07098320c11920cbb055d85aec3d7609bb0bcd8216c14b60e5b06ad830ec10f61efb06838331c1c7608fb04838329c2df60d7b05b382164c0b2089504d287e943fe20993064082484cfa20a531c088220c14ba0b18bf2cc384c2f6246591d9f8296c16a60a070492519662f1208c9065d85e6c100e17b1292cc25b412496259a62c8e93417365c598bcd9b166198e6058a62cc384c16a66059049287b1c1ab60e06ac2cc36943ec568598bd2981641129705984b69e342a0b308c11cd458166cd820e12a02cc5e242e920cc9305487f4c10660c33047285b9413ca48a93f50836bc995279a93bd4832bcf93256992acc8265cf2321f3eaaccc24bc17121fff3c8c833842dc20d49052487c4c2e360cb30b95821ac3eea17750f6a827b2ad3317010f8082bdc54821737058d87c6c3e660eb30525839acee317c998758836241a760b3b0b9d9b4642f36085b052d87b6c12f60afb0733831ec13f61f27075387f6c2e0e0a4725f45dc662f12091d068e8994c54161f430bee831743e7a0add368c8362415621fc93eb85b4661a7608bb0bcd8356c1cce0a672cf45e466a4d251e906c4834ec1676173b045d85e6c10b60a5b06ad87b6c12f60afb0733831ec13f61f27075387f6c2e0e0a470533967a43e864be90757835b4afd2441904178f7128833091d058d87ccc2f964019054a83a54a41208b4a00cc5cbc165e16cd178693fa610ae77e985fa834baafd3091d0574827a4189e178f25d482de297d3080107098320c104a0a230491822541326176d24d893fc41a060c5906409a0c2b3d30e132a788b734f2122e00a8f4c2e242f12091d068e834c415620eb104d887f242f927d71056e87cf4a2d250e904628313c113e1eef04cf8367cb41268e90fa182f0ca9e20c5d38b88d4341aad68e98bbc9cea417ea0e9ea874d45a43e260b1b0f8d87ccc1d660a4b0559839acd6d26d690fa190d44a9e16b69848e85e3c13de17ef05f79d82418ba085512d75b5a6123a1f79057499ea418ba1fdd044085cbc165e16cd0bea958c2a2d3091d0fff8290c12860d430ff7821fc8c12177904a58352c1d660bb30fd5826ac14da170ca934c5e249f12642904148384c1b120d3b0b9d822ec2f360a5b06ad87b6c168e1fdb05238299c5b9a08950fb68264ca2121ef127f85dea62f125309061359ea6123a0a95074a8227ca4125630a5d4ccab43e2573a985258392c3e660cb30b9982c6c3f963dc504cf8367c1aae5a091f065e6a6cd520c2705138389c2f360a5b06ad834ec1a0e0cc70b5d8256c1b125fc104c459aa6fba20d3b0b9d822ecf382179b052d8356c1cce170705338b734e9520894a654cb734b2e174a9868e8384c3da6099337d882b7414a654f0a454d42a4fd4170a985118264aa1532dcd3894582a65b9a7b28a054caeb494617f2986fa82f42be530ab906e75bca6199e0e3f06cf825fc14ee6a80a394ccb7c1a397b29be0497024e4527ea13294835b4c6536d2906bf838fc3f9a17beb694d54a4197e16cd063f554a61b9a28f4b294c5e2410520d890b9d8296c2e0e5128b894c33d4b2e15129844a85e249c5230debf14c21d4176a0e3d0b6a538a6d7a209f506b6968a2cc5309ff073f87b343f7d5a29855f82efc3d9a16beb914d3e24d4921ef13214822541a4a7ea12fa485cd41ada4828b214c5c1ce3120a5b055885cec1b114829848e8d7342fea09f5067a94fc43f4a63c914689fd241b3a179d054b85ddc2e3a0a9d11fc823bc41923de4b1e4c5e241c260c830ba98224c3f4a6989146882ac41b120d3b059d85e6c10b6097b0bbd87c9c18b217ad051497ac42e060b173fa483a7c1d5e098f05e78f08469ee42c905979d3241b5d42c9ae6482644172d5cc985c48e6a41b220b48ba64c330c89920c033da851326188616eb0f7587ccc19660c8b186483a6c56421798bfa4ca6a41cdd5f498bc4919243f4a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a558400834748d2a7f953d128296c2f020b8704a385d1c1c420db504aa83554165e0a0d056e82734d6e2172eb82ac384c12660a3304c9501567d320a08bfcac316c70520a5b0b5d8359cad4957958b75827ac3e660eb3058d8386cac714b9584a292e92e72b16eb0f75827ac1bd61f33065983acc13660bf307258386c13965d4104f15665610020d1d063a821d41aaa0b55305282b72fd2b08010fb0832042ec14e95b712827d418b60a5b234ac5aec2f8e0d6724725aa562fea6a6535dc5ca563efa4184a94ac384cc52b0d671fc650a56804a0800be4ac7ccc3ed55c95b3328a382d92b08e9264ac9b54d649749584c885dd2a92b3a550484592562fea5ce4a24ac2e6c18b6095b0bcd8296c1ab61fa706b38389c978a6cc1050996d94c2297715960485baaae2b0d3b04dd914528e2b082f1b6a5ec56123a173306359a852962b090b05658bfcaa62b16b906d094692862b08010bc482f441ba208510490823242f920c88a28ac32b4e5c9791591dc82f6ab22b0b090b8482e24166227b0a88ad1854161161158b8385b1c1c266465044987e94c2ca08ecab0ac291c101a6f24a30ac2e242e125a158b9889ec2d42b0c5d0fea82202e42b16b5290ac2f041101621593d68a012842b0de51ee282c6c3e361f330759835cc156623c10ba85e056dfca091cac0acab044c625080a40ac2474b7ca71e50f9985f2cf7ca263137f2c22cc1b660cb305d985cac1ad641e4bdf2cb6b43d695be5848e98f943e6616eb060d92692c7cb173313189420410560c2b0759826cc13d6091b34d25179680b25344bcf2c5e241a2209d1052888d02e3cb091d0595831ac83cb4a010bba5fb961bda1fa5063182f4a9dcb080306215db96ed4a397f048e95004108616b504f582af46a0972e5a9d283622a5cb0b45259258b9680b245b8a172c296c18b670e4ae72d4094646a562519405d39610020d6710438296c1cc2086110245a3962eda3c60a472d5a941c3970e5840087e8414c21780a072c39141a8a16eeafb2c304caeca0a12a7b2c304cb6ca0a12abb2c34741c260c6307319d712b6cb0d1d07098388c18465365856e8218c13254365868e8289c10ce0c1305098398c7481556585b882202cacb0b890635839ac3e660eb3056587fcc75623868b0b2c2894112941658bab85fd416bd5e6586b58a7949ccb0bb33b32c36cc4c615665a2d88215acccb202d070951996170e662504975699618f20bb8b532cfcbc72094a6584dd8356c16ce3f8cb132c7e9c14ce179b06ad82e6c197608bb3b50551969f123600b232dd6942f4a346cbc32c5bec1bf60879057c521961c2616bb04dd8296c1ab620a105b39c2a2df4b0e13065d826ec2f360d5b0fd382d9ce1520812b5d2c27d496494ba586c492c442f1153a58bc48ecfc136208c8bed2c26e410ad5da586b19e602db4b0ac50bbc536961ad20a08bad2c5e24796a0e12b2d2c5e247ff20bed0fb682322d34b091d24d2c5f8c13ba0d82a8d2c20dcbd4a4ea53f52c5b94c2495ea5870482b941a114ea5962487bcaed4b0845205255a962f126c25070951a9680b278f8bd52c20042f1279c130609b30414b6098906c485aec13620bb12652c232411e21780aa52c3474978a58a52dc4831d2b14b08011a7a92f143eaa08753052c38d42f0140a59f249b0044d915f25a5e28284ade4b1789070985aec2f8e0d67070e825b41ada7424b592db894964b17891e9a8c8d4cc4a0d8904c48296c2d7617c7070e820a4135208c8a292c244c1806348d05c15a496186a0a35056e823542f01612586f28f714163627891c435b89610020c6104b085e02ac4b0a5b3312c289c10ce6fc4bd12c5e241c260c27051385e6c14b60dc70b5d8359c1c3a6c258bb682db4e84b36a10464550967b1e0cbab212d2f1410e94425860185d62f04b1713054b85ddc47f22d251d5854096100226d52012c21841cc21780afe2cc7144bc96fc5868e92f14c1820a13043a831d418fa173d056e5af162de60908a5e2c9f941a3973c5848e82f8c2fc60ea315025f7161a3a0e1304b18298ceb8b0add04118264acb8b1f311d3d517162fee0d850fe7567165f227680b4e2d4714161e17cd0bdf547163d9a0c2d0b87507161ad22dd1058457b162f122f3f14708296c18b60a3b0b9d85e9c1b1209891b5f9f91410021789070995744be8a0af11d26833c413520871070e82904178e085b06039fd1411260e532a788238afe8b2a3f049257d162f120e130464832ec1576179b042d8371c138e0e1d06a685b4c3fd95345a2dc9891419ea28e1052d8316c2e760d8904c4985142f1217e507549591411921ef51af0830fac28b178937229f916112a35f51bd65b916441e0af50b7a87d5aac8b17890bf283aa411920cbb1af085e6c17b6354d046b589161b5e0c33200282434a88a098f34c294612a88b08010bc48384c86124f8925209c6141a76173b0bcd8296c19760dbb05a385d9c148e28e1046482bc417da3c4d0fd4825b413264d851f5f8214419a2178105d8916129b0b0d1d05b182f4c3f7a0ccca2c2c347415ba0ad51e3f5a6162e5e0dcd04975c61668820800a8c2c3abcd00a7684a0c2c2474152a0e95044f8277cec6176858497828bc105e1789264285ec41b120d3b0bcd832ec11920e6d382c87f14be526004a642d8014c90a78f91c6859216195e0cb91c68824dc2f9e71051d9f9c164637e0a5b0bdd8281ca4b20e251a3685d4c2fda0bcf05289ce043f520c710678914143e260ac3048f85afc2fc60da30f6a8306c3e6638bea282c2c6c5d461f33068f8306cabf17105840085e2411920cbb055d85aec1376179b042d8296c1ab60adb05ed834ec1a0e08fb062d82d9c1b12098905d885e04124217210b6882c441ade59d9049c82364112968058672820bc125e0a2f3002c24dcd5014005848e824dc87f21f9d042e8290c1c860b1304cb87cfcfb121ee331fc82f5cf1f209beb1fcc5ae46b1943f9a8bc8263ce3f216b906979e3e410ad55f98bf182f8c538e0ac32cfcc328c519169f9856085b041609) (ReplayFast.packedGroup 6 0xa970bbb82a741a260b3f36d6827fc115a0d2d0fdf839fc15ea17830b7596f343e66173313185b6b61866782511fc85bac13d61f33075985ccc3fd61ef3070d898c45bf20be2a0d6ddc542f057ead86f383abce25a50ad04975dab610021789070982e6c19760dbb0733962b42f0208c904c9837c457817cad8fa38231c2f360a5b0fed8374417a20a110488962b610023cf70bc4522b61be62b3539e2542b6965a09a13796914b4be5b4e2d04405bcb63e020df73f5296cb414ee0e2d3d96de63410ed5b2d857a889c4cb714b2da19687c041bee7ea5329650cb68a5a552d3a96838b4d31a0d7eba96d64b418fd552d8619994b615ea76e4a296c7f7c15ea7294ac96d8934df1a0daea496c346c65a1712d8456834b4126e0a2f3e16824bc4c624e2d857a8ab02ec5b0d45072285f3ccb8a1fcebd16c5f2c18561f3304d982fcc13e6410cb116cbd44740a0adcbe16c24bce85a172f057a97e32e85b698d0bdf550b62e2a36013c8a82742f05b08010bc483474646a26d537928ff142f020a290f6882c84176a087521e6838f4184e24250b6a56f362dd609eb0f9983acc17e61ef3208650f36155a6424bee6c5bf41b695dcd8635839ac3e660eb30b7987fcc429145cd848887b42f39b0dd105e88214454e149cda36685c2416121f310b988ba542f9e25e5207287f142e5e0d2d347251b362de609f30f99826cc2e660c2b332682202c59b0801048e834741b1e09af06e782f3c1a22242b05e88296c2fb60c5b0fad828ec144e085b18f985dec1a5a172f160a9e934110208c105b885f542f020b0904f9826cc18560ab50fca8215418ba1f3d056e824641c061f4104ec85db47ea1594d857a96f94dc9a1f330b9982fccf62a51151ae885ad2dc9b17cb3df2539361cce20870bcd8d2aacc9b0af506ea85ad2f49b1733055987ccc1d6616f30ff990432c49b0b8906f28f71416361f1b064d87ccc1d660bb30b7982acc101617092d0a82c22e09b17890709834b44765404d8bc08820411b55f8daa008ed92df1b0b892ec685f8c18360d1b1fa487ccc176617310b9982fcc1be6088105a48eac46c495d8d85c485b0c5de2360914a488ac4b42a2408bcc6c2bd444e25d74b4c6c2bd43daa5500b8c6d55941611518db9469f5542fc620ed056187c4c4c16768d8f8d8326c3e660eb305d985bcc1566080b2c8a5ca3618360d1b115687ccc17660c690b99837cc76d5748d8597824bc3e5a6f24a246d0a54125d788dad3282412b11b34050bfb5a23675621f312a4a8edaaa11b1ef5061f58236128a62e51b008399c16ce179b06ad834ec13764b94a386df834d5297b0d84a28362413120db107589f0e42f360bdb06438361c1b8e690d052d8316c6a9a65393c86c5c54142a56f4b486c5aec1ace4b951b009d9d2c21b7f95214a5043675625fc4bf06c2c546c02390504c48f63c1ccd560d8bc48384c2d760bad1ea0568362e5e1ecd2506caeb4bae9720d8709826247ff20d3b06f685e6c13260cbb32d25d03610020d1d063a9a49410e9780d850a82454ffe9680d8bc4834441b727f291dc885d2459117ff5851782abc1d5e0de7049b832bccfeb1f2f3fca9ead4b56a7a25052d92f141276173b04c382e1c1cda72f51a06836bc186659f522fac8bd4108a64f4acfad27d4c6ea0b2ea4fac2004edea63b50fcb8335c13120d892eba87b34bee976f58bfb95bd61002098915c8828442f021f2104ba82ed2e5eb0daf06198eb9499e942f584008262457221ef11a7c533d68eea78f5117a993d68c7227010bfb5e3d64f5a6e7504008335c732a1f9704c483624deea5f75bcdc82b5adeeb43390f668310c180608032c1851dd6108a27ad1d588215c86ea0b2eb9bac374416421780b1bac30b4bae9437586169d5d4baeb17e3066185b0cb0617575860d8386cc2ea1f33075985cc42e660b731b1a8b7442ea16175860d8fd243e66173316e85b9d62fee09af233a5d9d62f120e1d04d4891528ceb28050557834bc3e5e7ab53fca8aeb414b6093b0b9d8261c170e70750522825141cda1fcf0be782cbc13866bb504215c1d61002098906c490604165e4bb51b009a4e42f022e810f7887f3c2e5e1ecd1c065aed6e72a5794a5dad3e242e5e1ecd15c658ed6d96a0caf06d7830ccbe6a50b514029dad413225bd50f6085b04846a1fd90bcc8322c15161f33075985bac1cd636c704215dad62ea208911dc08db1c73517ab586b39a2d2b56b4e553fca8d8041cce0d670bcd8296c1b0e0a272cca5b2d68a6a0caf245a5d2d6176a0d8705c385e6c14b60e67345acd8048d2948b586d7830cc9e6950b586b98a5443e660c6b1b6357cd63fe66e351e1053cd6c66a36c70535839ac19660eb30b95824ac14ea74950f6096f52c66b2ac1042185bac3e660a2b0595829d411021ec13a4a514d69c6a09ff06198ab942dd60beb0f9982ecc17e61f73140296552dc6b27d11b63538d68c6a2bd51b529055452a1463584b48a01460ca1ff30759839ac82a9523585999b754eba9423585c585e2c19660bb3071587cac14ea5a40b21ac24741ae60b730fb98a5443e660eb305d9828ac16560b1b047582fac14ea74951ee287e0c117a0803047e56f56110222550bd052f561a3a0a27043398304978a096315f28284adbab178905d68384aebab65d52aeac23a42fed65d5ab6a820042f120d8105c0828c41c621f49067b827dc3f6e0c3704fa82d147a6a0e88ab6ac2f9c1c5e0d1d07099935419ba0c9306df82a3c13ea0b45105f87e9c2f360b9b3712953562eda2f3eb26ac2abcfea944d58f8d8326c1d660bb305598202cf6a950d585a293252c1ab1f513daa85d42feab0d8f23aa8283c1a1e09f53d1292f14e6a9475585a29ad52f6ab0b8905f08a8d2d6ab0c2f3b1c93252e6ab0a0f064782fdce2aa0d0ebeaac31ac1cd60d6b0f9983acc176616f30ff9836ccb22959558fa885d4417c23634b8aad39549d2a17f6b0aac8694125d4155851797952fcab2c2d06f1579566d8e0daeb72ac2e1ccc494e5584fa9e8948d2a7f95052d82e1cb329)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f50a321dda3416357a439068838bcb7056a4384a8987f41b1e5243849b9890e1d5e0e2f302182454125e17f532c19610aa887380d06d19671288870e1d3c21c25b44c895843b8608296c18b60b872701834bac08753fd23c1822e41972092f0bfa82f3cc7067d83214a51e0e8bfa5382bdc1c5fd4a0495b8384978c8d493f94b83b24a824bae7070c032d4054e0e8706092eb1c1c37646aed43838bfa9560afb070c5b052d9725451c21fa51fe65560ef3066583a14a9160eff2a0d2ebcc1c20bcc5055983868e838743e9a0b4d06e382f1c2fe20bf105de826d42f36085b188282b743f0e0847162856a0eff2a7ab5052d85cec170e790cb141c36bc195e0c33318185f8c18360e1b0f9983acc17e60b1b0f65827ac1a5e7f9507369ead4d01a0b2f052d8373c2e760b87270188254f21a17f71d5882e0c8a4a1f133bfe89342c6071f4306979e894ff2a5ab507369ead4d01a0b2f052d8373c2d860cc304e185cec1bf60b870be79ec342fee6a032701c20048ada176d04ba828447722737505da5a80e123a0a15104a893e46b6273fd3bfe9a00c48e20c5d1d58831ac1cd61f33075987c6c6f316803868e87cf445620add1d58824f413f20d31048482b0454a977fd85c482994138a0e591dbc85e44169222b117645cff660122c04a9fed17f4125e17f506d788bd48c7208450bfb96234e3fa2700a2fec24bc2fea32352812927f6cc4a71fd852d9ead41a5d61fd8b9a83abcd1f97efd85fa9ead2bdfb0d1d06b19769410260c1305de98fc4119a1fb906918283295fb0e210bc05cbf61c260cbb055d826ec2f36085b06ad8341c3ece0b67044a98874685978fd85fa9fe5463e568fd86579c3f291fb0e1905ac5c3f6b6fa7ea0a87ec2f6c1076179b072d8399c3e0e7055044a5ddf62f120c5b16da8296c2e9232ccadbec33a4efd2457d06975cdf62f1209ad202c8d5fc720a21812f628296c1d520c5b2a12823228afb5f3d0742833942dca0de7069b830bc155e09af2a3e85c5416660e330699838bc10021789070987cbc13260d67052d8316cb8fa1ee104f0950b2b8fb747d1adf8363ce1c9747d86c794fb2a8fb1f2f21de82f9ca0fa0ce3057a824dc105e4080a83ec363c1b5e09ad3d5a9fe5414b6173b07179c3948d4a0a15104a90bd42e5e0937041782bd455822af6a1dec5fdc108a0d850bc2926f29b7b178906e387f1c2f360e5b065d820ecd37b45cd0464526f6a97a0be73d5a8296c128e17470433838bc1b5e0d8f0bc4834743f9e17cf2c5e8358cbb4a081306098348c177a0a0d1cd79307417e26fa511a0552f6f17a0e5f06fb9e5b2f17b0d2d2c5ec24dc105e172f057a9a634c17b2ac11318502f61002092116f057cf61bce0be7069b95cf2ee7b0b45074455cf6943a08b9065c82ae43dca09e507178363c3e5e0aaf37ce9bd74185e0801049b82f3c105e09af06e783444e87a483d06d79f0f48dba179b05cd832ec1cce70e50bc085fdc18a209d1041d8396c3f8e704d0b9782bd43daa16b53d16930f2f87b0a610bfb92734987b0e6d05975d0f62f1236012a1682d9c14a2583d86ad826ec4681483d840093b7414c208410bfb946342f9e1fc535ee827442e220af52df29b93495024814b5eec34741c260bdb0bed820ec2f36085b072d8309c1cce177b0f83827641c060903056e8264c3e061fa5044a8aef45e6a172f06f682d8c43394edda36e85e6c17360af53d6e51b7617b648dcbd6ec20041712091d387285e042fee08c12df29b9343e660e73051582cac18d60a75062e92054f7121f290fc852376100209d1061085e0418b60a5b0b5d9e792debb0c2f04d79f2b49c9a360136ae8338c7ebe093704178373c10120d1122b6822b4c59a0b2eb6aec20042f120d1d0709824dc1b5e0bcf04178373c48560d11052d82f448ada1f5b073d8289c17b617db0bcd8216c19760dbb0fbd87e1c2ece08470f93839d416da176d073695a94132608c9059787e94a53a0a51064087ea4b29a17f7067887c2411126bd93f0e8f53adf3b0ca1354e8338c166609af0bc4830bc7ebe09a1049b8373c4c620d110b99822cc15660bd122b687ccc19660eb305ed822b41a5a17cb04b9824ac2f360b2f0b97829d419760af50f6a85db4116a08c9042a824a43f227814b54ec26bcb43a629d05e754a76b15a461cb14ec20042f120d1d0709824dc185e0dcf3e568821c48560d11052d82f448ada1f5b073d8289c17b617db0bcd8216c19760dbb0fbd87e1c2ece08470f93839d416da176d073695a94132608c9059787e9412520a510fd4831c48c3a0c812f0e85fdc19e21f0904449af6471ee7e1d8f81988b2bc3b263104d085ccc52021f330b989af128c3b76ad1006836b2b43b0bcf06178b95a943b1f2f290e5c876f3da716ca90ec20bc9039621d868e90d9418c67ee504de9e602983b0d1d06f68318c169a0c1305de9e602b03b171529f68d802903b4ced0be982c542e2a0b330719834cc93da0ca123f685adcf3da095ea3f6c363cd7da0e2f29f65afb6b3da55ed3cf6837faa7db1789073382d9c6df2179b06ad82f6c137679ccaaf6d67b46c0217ff3cf6c2bd489d959ed8fbb85bdc6c0149ed87099c5b4146e16b704db87ddc2dee0df704c98399c1ace0b670bcd8296c1ab60bdb069d8316c13767ced38729b3b2f9db36f9218a9b3b6ca5a0836a676df5b41942436d06179e3b289db50ed24005e3b61c5e0aaf049b8363c135e60eca876c30ccf31960edbfca82004d6da0a15048a82bd4558226310bfb8ae44142250590bc05adb61002456d050885e0411825f2ca1b6d61b482d97d6d849b9c5b2badb70e53b505b5b6417e17fea6b6c7e9c2f360b9b3872953528adb2ef905e85e5b615ea54012c0a5a5b6e1ca09af3fca5c5b615ea5280a8b6c37dc135a0836a0b6c379c4b2a626d3d1c929b41bee083706569ecb28cdb17e305f19cf14198659f8a536c36bcf31a0af52400589b6181e4b15072f832b4165a1f3306198267c1b3e0c6b16059cf12b0db080904178263c123a7ead06ce82e7413fa) (ReplayFast.packedGroup 6 0x17810f9087ed42e7a16d4a1d9c20041a3a0c8105a087ed418fa0b34aad9c29dc139a0876a2d9d59941b5e50d50bfb9bacc14b616bb0be38359ce91a704d2d595bace18b60b87051392f14a94a740d3d59c2cbcb56709cd0b975aacede6608b9065c82ae42d726b890bc48384c71a20bcf06e78addce9ca777d1b008ecb41c3a0bdb158e85e6c165e0cbb0f668f6cc2e5d6f33bb1c95ccc2dea6332ab99c20bc1d5e0937065794ccc2fee633313d6919d2a6677d333199c34bcea660856be99c35a4ba67326515608b744b3257533ac0e839b410020d1d3d5a96ad4ff2a7a25052d87d6c14760b8704a385d1c9c060a0d050a8245413725a8334e2990cc15ba34f506de82ef416aa08cd0bc08248416da176d04ba895843da164338400834741c260a3d071e824f4176a0a350bc0828443e820b6d0bb6895843f621ed13c328b71417da5983070e85d8c46f173d3858a95192a7a70b151b008399c1ace0b670bcd8296c1ab65714aae9d6e4c2fa60b150b8a8d80416660e6706b382d9c2f360a5b06ad82f6c1a760d8704938316c137674d3067a85bd4e5a56ad384409928c9c4572d3a16985d5cc3fa4fe2a169c363cb9a57cd38be48e9bab9a76253042b987f4891974d38757824dcf1a564d386b49634c108578d386579234ab1a7084516e89958a91a76753065c85ae41c5e6f5304979a3f471a16f538b9a8363cf4a642951c6859d4ef8a6082f39a985d5cc3fa416527f15cd4e1b1e4d533ea990a5410ad7d53b6a99a3f410ad6d53a24687d5a9aa77e53040493e24972a451524a9987f482a65052a4a9c7f5c1cae0cd70fc29683282a717f523865f94e2fee0daf0422883d48ca626313b529d4028ca74a5304975e94eacca08571da682f3a94a7625304fa85fd411ad6253842b9094ea7da0d2ebe29c20bccb260ca107179638c1b1e17f727c49ae448a2a0daf0597918e4b419505385a78243c197e4f8935c892e548a2a0e1f06f7828fc130a5a0cbdc9cab0447815b93b52190f8c10120eaf339c838bc1b1e5d92bec9c27d4e9695d93a649832bc71a2569329b15564e2f360adab2c9dc64c64ca62152cc9c5d441922217ea4c9c5ccc1101719386f28f71455820b1b0f99835cceac56e9385858292c46197693baea836baad2708572d4983a84126e4714ad49c24dc105e4f1306f28f71416361f1b0f9983acc15667892a649ce344b2260ca12a899a24c10ad789386b985f2c96256893849b820bce626409305a29fc4a81275f133f89d7f8cea255f13a64a824bc9e2732651f3f91c4c500a6b12a389c2fcc3e6617cb28405ac4ea8024b13b1f185ad2e6273dc5058d87c6c3e660eb30be582accd3467513a2c192f8aaa2717133c0982cfc9d2a1ebeac89d584c1d0a091505a282514195e5e1306198bd7abc27093706d785f3c105e40a8ab09c20bcb8265a12a309d7b142fca25acad09c34bc125e780d297298b92a42745e5050a824bccfea0d2eae09de04ca0256c138bc482e6c48aa38290bcd826a48f117813848e827f42eee09d71f4685e0aa0270937042b94a049c5a23c0aff1c36bc186639bea7f1c20041a3a0c8305ca85e541cba0d5d3ee682d7a97c76e2504975cf8e1b9e1eb905e758f8ea42a1750a1f1d6b8c1d0a0eaf1c6899ce4123a41e304fe85ddc13ae088f0bc19f38c1ad216eb16049958a83c7082f049b9db8c10ad6ee3a72a827d48dc576e38bfb835a4f5c566e3a72a91b8ef44a4bc4bd71d638ce2c55ae3ad31833d4d1c609373e71820bc1d5e64e2be71c247413fa09d7044785ae4835a2dd0b271c215c2d7217f72c71cab045ba168e39c6882e24dec61fd10418825242eee0af728d25bd8eeec60eaf35b15dd8e123a09fd0b898275c2f063e8d29b15ad8ec6c6082f3cb694d8eec72092eb1b1c303c5582540128408243c13ea0d0ebab1c5d44aac70c9104405958e13d60beb075982ecc3de61f733d315c58e171270230f9982fcc16363dc5042182fac4f520bb305a487dcc46497a63a93182c22b4c70d8f04179918a94c70a27043397c92a4c73e990ba85898e10020d1d04b18358c15ba173d06da8388416696463849b9a18a88c71ef5298a5e18e108a35b104845a18e8b460ce52bd185fdaa0c717070be3838742f120e132e4a8a3841ba63bccabd1c21141b0a17850757838bc1b5e0caf3cb685f3c125e1fcf38fe92f52bb470a5b04338284c1826092305118d4928b470eaf06579c68c2fed69a38f7a9c854842971a3a1518328410ae16b906d08b74415660eb30f8d8f71441ea6aa33aa194a8c170d6aa386d7824bcdcaa52a3852d9d08c558142a39c689308c10ae0d6932519e8e4fa864f22b251c31ac1cd60d6b2ee687ccc1d660bb306b985bcc3fe60db3058491c8c11014f23b71182204d64635b106d751c8e17120a71321182d22d64717090584829c41ae20daf28c69388cca461f3306b9823ccc8460cb0b291c2e2417e608cb05a485b24c8460b730bb983acc13660e1b04e58a8b2dc4720f506d75388e123a7a2306f9896c41766492cbd11c2e24123a1709058485cc414e20b4905f987ccc55926c2391588317298475423042b5d08ef56a2624aa11c35a4b045642385c482b247d320d50ac11d2b0c1c5e7d4333e15c08e17120d730b7987d442ea21709058482b2413820d2919e059f0e179e16f53ae18f714163646430f9985f3c1ae646c30fa885d443f8a44d506e75d70eb3860d2f261e87cc49d4a1708ace1c5f3c8d861fc504128373c51c20a5b05138219ced8639bf04975db0ec1824bc528618284a8d870d2f0bb6896b2b5870923051194d9295874d433ea1834bcf44a7ab5052d8336c10ce0e2f05e79fa543d724bc530608373c142616f528615c30e18067950a861c347496866b430be792f5412460d23056e82cbc3e7a0e63312693b9472296b43a3218bd02968716eb05f587ccc17661f732caa5f50e2dea099114a885d429a877a432ca15d50e10020d1d05ca85e54176a0b5eaca1c34bcf56a0a5b05c3838bccc4a0bcf049787ae43dea236506e782f846f4a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17cd16e890714bb9a642314f25326ec1d60880ba4dc30bc8935549b84c19722ac9370c33288d5126e813617d30f8a82ccc65c2511b0f97839f4b569409baf8d834548e355f1bae8d87cbcb56a0ce30619839f4a235471bab069d46c14b60ce306199446c18b60b870513839f4b3295d1b997087cbccdc60daeba8dd583414b66e5506d75146e185a36c706b582ecc1b662dd132515446e3e5e0a2f04c7820bc1c5e6e1bad0d83a1419ca084506c7830bc126e794aad0dc3abc185e621aa50dc5f346b6220f534255886ed03608b90b5c834dce5d67f953d5a8296c170e0d8f1c6897bac87d5681b86c7977ac1a6e67eaa80dc247417e61ff30f9983acc18360e6b0bf185b0cd84567eb86f39912c10d20ce906578215c126e4ceb3175930f287d753ed1b009380abbd70ca106f3832bc17126eeb0be887f4410625eeb05cb85bd49d4a4da5041b907ae11d27f95371257bae19d2610cb775c39b4a5d60d3739759574cff2a48eb214a87e5c185a0cd6b975c33a410ad52eb8b7a9964ac5d70c2d2e75883d45ba15ceb8616883d4d5a54ceb85f385bd41c5e6593065085fdc11d20d8f3225523aedc4a644ab875c5bd4ba6550eb867a92832c1d70b890fc487c4488955f6b875685fdaded761fd05cb53dae18360a1b0f99832cc19160a7304c583a6c3f320c530bac87eb42fc1436ba2929b5ac3e255d6b8b6083a62dad70ca306529ac2aead70c1106f885e02cad7093730558296c2d760d6704739c6ac3f4e0a670bcd8356c17360b47045d969acc8d5566b848e8317411fa7c950635569ae1bce0eaf04179dfa4a4d738d13135c24bc84d7091d0bbe835f410ae0caf051795bcc18b9646b86f3830bcd0d6572b31d55a1ae100217890518838c412621eb706db823dc3dee17b7385583a242f2e0c372dbe820b418ee081d294a8318c3e9963ab8757828bc8b560caf0497820bce2165d6d305e85fda8b570caf3bf49c42cc9e569ab8597820b42fed71ab86f3834dc125e0c2f2a55828bc1d5e490b045c832e415720bcf06e7991941a3a0c633f728304c102609bd051e8347419060add100587bf2a9570e13073e8304c14260c6305298264a915716b91c285c2ae2d726cf2a855d18ac1ad560ab862d85cec128e174705138219cce56572bbbf48e342ce570d1d27e5839f486ca0c1305098398c18c60d63056e8208c12460a2f0757832bc100217892d15828c41c620ae70f5b85edc18ee0cb70f9b9dcf4434a0985061b835ac105a1f312315c2eccecca5dccad15c2834125e21a50735835ac1d660bb30ff9836cc105e642b06f3898c4f055642b86f3940acf0570c2f0bfb9e42cc1966bcb0697540ae10123ab10597917142f9e082d3eaa53f2e1bce0a2f065783abc125e082f3bf49582ad797178907098264cb07a0b66b1e5d23cce81679cb04f88296c2df61ffb04a385d1c10ce5efcbce5c384c91e6331d052d828ec2e7616fb06fd8251c2e8e0a2704d38219c10f20a0d260e9832ce9962dcd296596dc41b8d52cb8bc4838743eda082907449482c1a9a4728ba65c5e241c267d4b046497d9413260cbb0bcd8371c16a6774ab065c200417da0af13b9e85d343f024afcbba5c20041a3a0e13070e8294c41420813049e8353415f2773d0fc0821c2fa971789073382d9c2f360d5b06e3826ec50f1454b9b3e99622f297173506f3828bc2fee080104749d92c18c2096105f3834dc8b061780bb25c3abc17ce0d373609832bcd8960951041788bd48bea608d052d85c54e8465212b625c215ca7fa22f50b8a98232c8976ab32ae95112e3fc20d50bc25c33a4663a4294b425d55948389484b9ea09c12e197616bb04dd85e6c14b60d5b0fd38289c16ce5f64abc5c3acc2e660b733ab15ee2e663a48f3214a8296c170e0a2725e29d03287176f25052d8316c170e0a27214a95292ab1758732ae95962e2e660db30f9982ecc18360d6b39e25c62e3efa68f2a8c5c30cc3efa3e7f32695fa2e1b823dd4af45c3abcb5156e8b868e837b418c60bd30f818e9043fc57a8baed190a2ab5177c8b1ee287c6c1d660e6b10d29964a8517560d3d5a5f22ea1165d32ae45c2d9411ca16e51ee28d7543e360c9b075982ecc1566080b16e898352a117430b10d25822e1666797304095fc2e10020d1d05ca85e542dbe0ddf0faf9f64c16bd7b0b8f668270c96156b0b86768334a96172b273f2a5cc2e1d5e530bbb799b3cac6173335059750c2e18d60e6b0f9983acc1ae61ff314029f3caca17091d06fe829d2f2174f89218498994bec9490bbbf49c42e195e082f2b055842e1a7608bb0bcd8356c184e0e67053393d92ac17093736798215a8c1770e53ff987e6c18b6331d06f69cfcaa41708010b9d83a24144209f13779821044c01740b859982d141cda0e132bf99ffcca0163f8d06419e7caa0171789070982fb4fde57ff387099c39418b60a5b314a5dfcef1e60992abf9c318c1bda5df3387287e6c18b6331d39f9c216c14b60ad105dd8ef04cbe55df3acf985d1c10ce4c1d06468204acbe717890b5d8a7e2f3e769f30733567ce14b641f2b4f9c5e6c188e0dc7040683872c3e754f1146f507ce19065614bf79c35b494ca08c8b779c2004809a0b60bb79c8694ade70c6b0735835ac3e660eb305d9835cc3fe60db3140288f04f9e7175106488ee02d9e72ac111e09964ae9e7172f06e6836bac9e70a9f32c987d5af1e70e13044994a52d1e70a2d347e523ce2d7617c706b39c132c1e7178905cd8316c2f360a5b05ed85aec1ba27cd305e851dce2f120d3b0b9d85e6c14b61fdb06e882f44817a0aa91882575ce2f12354d1f97820ec11920e5b04d48a7caf2e717890533975445e7d4973840085e24124208f134de505ce1002178905cd832ec99494e73848c87d02ece70b3339e994f4cc65146738bc485aec2e0e16c7342c82322e4e70c5b049d85cec13127c391d268cf942f361ff1056d82f6c18a20b110b68561ced56632e106d79c1ceddc60d2ea839c20041a3a0c5b0b9d82a1c130e0b8705139298cc1820d8904c492f148766) (ReplayFast.packedGroup 6 0xa5b06ad8289c10ce60c1253182d9c978a7e272fb29811c165e172f0be7827343e625126b053df09c646a0d2f21459e89414b64bc504c38219cc1824a6307369e01cc4c60b2f0b9787f3c139a1771114a90714e0461ef30f9983acc16e6595535239cf8ad24f17f538935249e844e17f6b893c33a4a04951278b7a9289ac24f0e7133045049e144e6c26bf13c34547a824a633060826ec67725b64b313d5834de49462785c482cc499360b48b513d489c2de54a27b81185c24a44f1f3328235889e1a2a484aa113c2d14d9297c27b7fd83abce84d6c27a5319f714c181742784c7828bcc84f41c7065c82ae42d721ee50672838bc105e60278bc48e3441b1e0bcf06578379c126e0dcf38e3834bc1a220bf53f7e9e3f414b6696d0bb685fdc4b5a3b910bf287f1413a217cf05289fcec11920bcd34d59cbf42e5d71c79c688363c970561c785e69c632838f082f07178363c9d8d6ec786b69f52a9d8f7f872d6385bd46bca6495042b5eb1e19424664ad63d2e0c125e0de7049b9231c15ca16e5042b948d41b0a178506579c3ac1cfa0d2f0fe785f3c13ea7a8aa463c32bc818e75d506b48215a818f75d5042b93d1cde8f0ca1383953d1ecd360e7d2ca3835cc16e61f33075985ccc3de60d2f30a3827d4f44a0b0928318c8d4aaca0a5b0b978219c94c6780730605651e2ea20c9124c987ccce04661478697827d4f44a5063191a8296c10ce4a6330609e01c2e5e09cd261e5a91e123a7d4304c885d441ae61f73321a87ccc17660c8b06c582c6c17d617990fec8f714197a1f830f6e959aaa08f578b0f795811e1a3a5ac307095fe1e2e6a0af51b3e832bc1bce0937294383284bb0e55d331c39a6ace6fa656b318558e1ed3565307298592822bb0f0e7d10d2835ac17660db3131888f0410ae17f73bf49418cd8262a173cb98d5fc720a0a5b06098284c8ee65d731f978289c441e35e1203d9f7146bea2874a943d241ce60e548732b58cc74890e70e5073e9e42aa90f588731859574a890f506321729cdf2b10f0e7d3bf49418c772a0a5b387285cec144e086704c483624f536220f150b8304c14263f2f1afa9f714c8717307a05d8215aa60f178932b59101cf2164f893906839f413e20af1202c82324bd8a17e5287d8a1d2920f5107260385fdaa20f69ab2ae9839f4434a0b2f0bfb831ac1cd60d6b0f9983acc176616f30ff9836cc7562433b2d9d85f3c3f9e0d2f05fa9ea2a980f085706b497a2aa80f77e931355901eee760b96a203d95acc7957807868e97d941cc60e67056e85e6c2e7a0dc706da839341c396ffba37d8363c105e0daf06198263c1d5e0caf3efd90fea97f70b892f4d82f92a7f70b012c5d8345a87f70a2f397d5f7ee9bf60e2f3b7d8e3429bf70e2f3b7d8379c126e08572f7d828bcddf60d690697827d4dc3641fba28d930f2fdf70d733e7957bee108a6efb8bfb93a541a5d76fb8bfa90a547e125062a37dc363c131e52fb0517836bce5f758bb049754bee2e6a6cfb3f8585fdcb1f645e4b67dc36bc1866084506f39fc2c145e558b2c7dc39f4bef568fbba4d834ba91f70d2f04fa9d26aa1f76f7b22f2839f4f7765f7ba72a834badef7657b04c7975ec145e5b7b39bd51dee19760d4d297056dee19ea461328468235ae6f7092f1c688379c126e730b042b575ee80b24ca9067a8379c126e526ab2bddae9498f679a90bc4951ecf54a5a7b06c48262494f608f1046485aec13760a5b06ad8289c94c60b672db2569ee1a76469b3085529ee10020bb10bc082e6c892a179b069d9a76413114c7ba18492f14f215547ba3398296c18b6173b0513941cc1b12098925e29c12cc041407ba3398296c18b6173b073d85e9c10ce0d892ddd82622f7773dd122f256eeea776790b32b5839f4e6f953bba0dd85f94bb76743935c8576eeeb7664390fe29c9caeb770e130528823c495a26c590bcd87dec1cce2cdf04c98394cc3e541bb8400970e4f57617a50528823c4a1fa1781052085b42f5771789070982324c8720cbb04dd85e6c1ab60d0705b3822543f4a099330f98208c90c944bb870e837b4917558bb8b9a9f4ead1773e7d0584522ee1c26096d06b69f52c132540bb8b5c94c2afe7761fd10d2835ac9cca7d54bb9dc20248d02376524cd51ceea15617312f3256cee1b0a723ab59dc2e2417ca0d790b949e502c6777383247e50cee2f0a5914be9dc338c18661f7d04c783abc195e693b0fff822bc3e5e523ab49dc2024108a0a2d2d1d958ec2d721ef506b48379c9d4a388728c5558ee172e0ce706ab9a8ece4395a3b84a89c62ad47716b938c58e342e4772e950584548ee125e443b0674823a42dce0837060787e5c2d72643b8f7a9b3ca88770c2f23cd822e419720ab90b5c82abc135e0e2f282d834dc1bce0d8f05f38384caba61fcd0bfb9d3cc165e085705e78373cf336460b3c7e9c16c8bca1fe5060a9e96ce2b6784320ed85e6c1976178904b6835b4599a6640a0edc20042f120d1d070982d6c17b60d3b05bd85c9c12da0d6d04c99ed6ccbe608c9052d82aec2e8e0a27042d823ec3ece7f5b0628833442f025eb105d8828e417a60b63056e82b549ce57f5b84008384c2da20c110bc087bc415120a8d3cad5ed6e10020e13052882bc48cb616d1054485eec3f760c1105468296c1cb617810ba3833ecf2b71f4d0ba682b4c11421f38b8adc7e6c18b6085b052d82eecacb6529532f9829447781565b8709837b4efe5465bac2d82002f4b708010bc48399c12ce0d6705b385e6c10b60a5b06ad82f6c17760c5b04dd835b4103a08c92c2dc29443f52756b0b685c16eff363d1ca82dc2b348b3638d0a02dc2744ff370e1305ed820ec2f360e5b073387f1c8885479b86f3820bc126e0af522a59166ca2024d013dc98215afb370a6b0735832cc1d660d9b0f8d8c9c43e25459b84a896df2f33736013b3990b941acd499b85c487f441062446305cb5066e2f9e4bd50fe757a6e3e4a17250f8982d2417c24424b34dd638ccb25469bb0c092f12f537098906c4836c41d6260f31ec7905cac537)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x501b1d58944541942678f104a8f6d42e5e466d060d87ccc1636099b21b559e3e1c26172f23368306c3e661f8b058d8266cc62e1fcf21298d804851e628f2f4782f3c134a38f7066287f14184a0dcf04c985d4c3e260cc3060193daabd1f0e13069790dacdad60dcf0f8987f14a1820d93041d8264c1cb60ba511a258a3e4c0e17cea147da23457797c8fb787824bab91f1f3104e185f8c18360a1b068d87ccc19660bb30fc58392c1be61779048488fcc1ae22a54af87d9c3cf9ed6f0fa2cd8215c3dea0de7205d59c3e159a5e0f050b82adc10be0a9f22cd962ec1aae0e5f0f7a834b4115a09ad06cf8267c181e350d06d08d6942f96082b0f9983acc2e660b732ab1922aabc1f560f0b5c8e344c3fa092eab07c24bcb176520f054b9c83c12a21ef53c095c83ec3fa09d6a907d166cf81e0de73a075f03e17121fd104189901ca2d9740f86d7826b42fee085706b499f9ab01f0aad217b5a03e3e1e0ead217b5c03e155a0be73007dbfdcb0ee177f0fbf90bdadfef1fff0fcf8317c14be49f6b3fbc26bcbdee082f25fb56fde871655b3041b52fde3ffe55f70672822bc17ce0c2f069b828bc131e0de7343b557de17ce45f6b2fbc338cb4ed45f786f39fa84b3ef0d3730fb927de2d6e0a4f064f90bdac3ef098f0517824dcd9ed5ef7869b87ffccdee16b92b32822bacdef082f04c782f9c1bce0a2f049b90bdcfd4152f78f8985f0c715542f78f979f3de185e5363367bd53dc125e68f7353b553de125e68fb0bfb907ac1a5d58f797af9e9dad1ef0c2f065783abc3e5e58773ebb8215c1ad25b770697827d4e9367a77065082114da6d5b778742834bc13ea749b06509b4dc2dea6a46bebbc33a42fea45770742995dcbdd60d2eb2bbd25dcab154577bd3b82114e2ee644b24bbc39f4ff6d7177865090a54f0960c5b0b978296c2f9a0d672ae98d8046d8e22153a465e9de1b5e5a7785999d45ad4ef5477074283394108a0e2f075787cbc185e0daf05999d8e4ea2d54778717991de1d5e0c2f2fdb923eab0ef0c333fcb5a1de2d7209e539759562c1cfa56653fdbd6ad41a5d5fb7865091edc19d217f5214a87cbc8b0547b7a1db822e42e2a0915104a835a43e5e0caf22db50ede195e38d1042b87cbc1ad251b70f8a834548b6f71b70671834bc13ea41fb324d5c6decd4e0daea8dbdb4dc1b5e7f9705999909c1c8a0d450fe785f3cec720d2f3d5a9e89414b64bc505c3839b4165e1f310b7a820041a3a6a27289393694139a0c7106b8839c42e5e5a550620822046faa33c106da85ccc156616c5061a87ccc1d660add06b982c2c14960acb0ff985b742ea20be5050c82fe4d6756d378619834bc13ea621b1b63831ac3e6616f53f7d5a4ded1ae0acd06d78db1c2f9a16e30635829ac1cd6096b06b587ccc19660eb304d982ecc18e60d730b7983a2c1596088b0ba587fcc15161f1b0625836cc756265d70fcc99f5c155e08570674826bc1c5e172f1ee8834bcacca784b3a995df5e16622a7b374959f5e17122dd11f3e93694ebae0be525fd85c948c4e0b4905dc82b24ed027e8b06a85d75e14ca788d26d25975e164a36c70b71831ac14d60e6b04b5835ac3e660cb30759826cc17660acb05c585d2c1b361ff3054587c6c18960db305f29735c17720e050b8c82202b9af0b89178085b14158a1f1305a485e6419a61f29041c5a35e1b5e36c70635829ac1cd6096b06b587ccc19660eb304d982ecc2de60a9b0ba585cac10d61ff3049587c6c18960db31d588f9f417121fff058482424110216c106609695c14ca1f250b9287c4c16920b310f6482ee4ed020da30571827b418a60a83328587dd2b4af3f15352bc2e246d8e0c6b0535839ac3e660cb3075985bcc15960c1b0ba587fcc3e360be5178085b143e263d8705a45415ed3f23dd51fd35015e1b0a68babfcbc5f4c16ca08e50b72837947b8a35d5058d87c6c3e660eb3063985bcc15660e6b06d79f65e155e09af3c4b9aa5c10124e973ccb5965e19d221953a135e65ebd2e095106749890cacca092f071790e2cf7167ab2af4bc215cdd2f16f5334d53a5ecd2e09510f7a9582acd2f72eb2ae98d9f4d3555a9785f68ff82d52f44972aea8bd7ce84e5c97071793fa4b7cd5c978f7a88f0441a242150fa891354e7c54497bb49824baf12f098310d2838bcc2aa7693238b9599410ae5be7067490e2cf7160b2f0b9782734ec59471785c49526c5ba21f510ba887f8415924054b18bc5dc4f0c61f31044082ee42d825442ba8bdef9c17ce5c1706f3820bc131e5e17049b9845c924e092eb08bc7bd4195e0a2f205d5785e1ad26617049b832bc145e67e6b30bc24bc126e0caf37a39485c14b6428b06975485edcaa76a70bc28361483355c178434823a47a82560d04dd8296c1ab60b6704178263c1bce0a2f049b832bc2fee67e704979eb1c8cca412722e299a9acfcf1ef506d097a2af7cf0be72df3c20bc1bce576704049cbac1002178930d38e2d4fb4a085704c7828bc126e0caf2173824bc646a7b83372a9bb8c8b660a5b2dc985b6c1bb61fdb0b5d85f1c1ace0e7d070e9e0b418ea0c8104a09fa9c17520e50a173c34bc1cda0b2f34d596e4c1cfa21a50635839ac1ad61f33075982ecc2de61ff306d98eac44c62433b2d9d85f3cf5161fceabb3d7a9cc34e0a151c5a9f69417ce098f051785fdcface422704975f59e10ae0be70bfb8d9f4cf4e4e67052d8316c2e76086739339c3941312608b0509839f4aba6630b23bd975b29ccf17c706b3923cc1c3a630b2dc9839f4772a41a718425c99e10021789062d85cece1ca0d8904c497e9cd0ce1ed10554824842f020ab116e25a19e2f120e130bed8216c158e0a530414823b2bf4f0801106f8290482e65593058859e9e10022b9134b69fbf45df27f9526b68234414220a5b0bc085cec131242f524b9823c4c61609bb26de96e4c1ab60e1d073e82d9c610961a785f39d09a834f70e53cb95fa9ed24e1ed0af53c23a419d21f96a753d1cec434976a7b4938215ccd4f0d693b1c828bc2dea60a71ea0958341376) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56650bfb85cbc165e0ce93a728d804af7e59bf3bbe8ecb417b6083b0bcd8396c19761f07213f8db1c14d62c152be7832cc2f9e088b0ba587f14112a09a520df87f3a84ff0b890bc4919b4725a0c1b068d87ccc17661f8b05a5837ccbf8a5c8f0be782ee43f8a08951e968269411921fcf0664946faaf7f5dbf23368e4b4cb1635f3050d8346c19660bb30b85837ccd11a0c18aedfcdb1c14d62c152be7832cc577a088b0ba5906fab37f0ca1110a97f146d8e48aca8dfc2d241b466126a0dfc368ca0ad7ebf84d683ab4ad7e0b3f1ee89f23aad7f58bb06d759afe1bce0aaf0f978363c1a6e1fff0457972fc17ce09af1c689cb7ab97f0951067482f9c185e0a2f04d79cb7c11720cb9055c87b9419ca0e2f07579dcfc125e67f72c3798cfcb119773fac5d92cfc1b5e0b150ff282d148a7e2f5ea59fd62ec1b5e0b33301358cfe145e63df0742824541a2a0b150ff28363c1a6e453f85f39f8fc155e7ea1309f91b7c2d7216d6b09fc26bc71a27cdebf1fc25443e5e7ea10557830bc1c5e4a3f0b9a826bca5be0cb9323b528fe125e58bb0657836bc1a8a09af296f832e415721ee50be78373c179e7f3b05e69a6ac2e5e53df37ef832ec2f360dc72b95912eadfbf17892bef8294453f157df840085e24ae56405b0608838442f025a97046454f7eae56331cb1efd7b7c19720ab906c782abc3e5e1fff0457834dc17ce41df2c5d836bc16660c2f1c68826bccb2d41df8497826bcd4ed5edf86c782abc135e0d373f5082f9ce5bd46df8fff8225c12ee0b7f0fbf9cb7e3e5e52df84c783abc1bce7cdf8657830bce13e1735049b9fd7c145e771f2c5d8bd7c1c5e0daf057a85fdc135a540732fb5fd7e10120a2f37afddc7cb1760e7d10d285df41afa0c6b0535839ac12d60d6b0f99832cc1d6609b305d985bcc14960acb0be585fac2f660e0b044585d2c17561ff30f8d8312c1b663ab11ee2898c41c5e0daf05999267cc38e799f056687cd4105a625f04a8909aac4bf0e13397585cbcad3e085734d587f941c8a0d453bf487f3c2f9e662737638296c144e08672dcf82f94a5ee0b2506c982f3c13266e8b06f694b842ecd5b9f85c48384c14ca16c50f6282d243e260e710ba98282413260c790611824143e461fe2bccfdf55480ae40e52b4f5267e1d0a0e6506c295a7c179a669f0597822b4cbee0cf52a0355a7eb13e172eb34fc2bd4171255652f529327c2e620c99044082d242faa0cb50410834345ec94c9f85c497a942e62088105a48364458cd589f86969889ce3de65f6b84fc24dc1c5e092f05179603cfb9e7a392837836baee3f0be72df790c7c2fa20ae7071b85e5ca63e6c1f0bdb54c7e2e6a6e973ee750c7e131e0e130fff9d87c15260e93074b87ddc15fe0dd7248f9b07c2e7d491fb08f82ab4f7de0dfeb08fd61dcbc3e4c6f06ff5787e166616f5334d9d752ec3f7ea1260f87c5c1cee16df0fbf85b5cb83e0acd3e4785cd4ea9e0c3327b75707e85ee6c1f8f7a902ea983f09373bf78379cb03e08570f7a94c2ab03f74ef34a79253c2fae401f263785ffa803f0ce327f793b3c168a0a8ea7f7c35a4e1d577ef85668379c8fdd67ef8619941ba8fdf42cf3df7c30ccb2dd5bef84a897dbc2fa60c3305b2823942dca0de51ee28d75416361f1b0f9983acc18e616f30559839ac1a6e51eeb8f7c33d4cad551efa3778263cc3fa0acd3f50836bc1bce0937061787cbcfb2d46efbf50833a4131e0de7068e973bc2eba1f770b9f9c03c1bfd5cefb2779d3bc989e494eba77d803c2fbe694eb277c5adc136e0e770b7b837dc176e0aad0bfa961bc9f5e5bf7292157dbe1a6e1f2f23b753dbe127e486f2c07941bcea9d476fb6379adbc131e656eb5b7c7ffc1a020e17048b8325c1d2e616f0671962eca0de53fb2c3785b9acadf09372cb782abcd2dd596f8671931bad2df6c6f049b8363c185e616fbf50838bc135e0de705179c9bc131e7c8f33879f1bc1a5e4a6f0404963da94df0e6d34d55c9be2e6a7c6f0f6782ab4b3ed7c6fb4a782b34859d6c6fbbf49fa8298df0a2f2c5d82abc125e0d3728379f73ab0df0ead06b099fda90df1f7f37e7824faa0df0809042287cbc195e098f2bd79fa829f5f092d3c2599fdaaf5f0de704d79a53c159a442f073583acc3fe63ab13ed79cbacd35d7daf85669bb3c885e451b0635835ac533a1f3305d9900bc5f0d69af8709830bc125e0e2f042b95994f9ee0acd0f96824b4dd9e442f059785cbc12fa0b7d349b831ac14d60e6b04b5888543f9e1f33065983acc13660ca1063985bcc16160e8b052582b2c15560c1b054d8222c17161ff3054587c6c18965d6b1d58928bc577a17cf229782f3c412a1f9904d29d3946c0238f7066287f14184a0dcf319d8264a8a5f7a2f0bcc8ff043e260cc306f1938bccaca17310fd682424171a170ca717c2994178a0bd915a08364454a97a2fb517829948b9d6a2fbc1782f92945f702f11f982e24d4ae0a65059287c942e4a1f990f8982d24158677d6a217cdb1cdd9d782fb2b2832943e260cc338615c0be3e6209c336d295f3a805f0d730b79836ccc5356fcf8f8b839dc173e41ceabe7c31ac1cd6096b0f9983acc13660b0b05258306c3e360c4b3d855f73e17ce0d3704d782abc145e7ea107179873a8b9f0b8905f2827141b8a0b490f8985bb4fb3561cfafb590bda839f1fff04bb9a03c16fd6ecf84229b93a9d9f0d1d06d782ccc155a62cf046e9b5b4151e67f70fd388204dc4962cf87179603a859f1fff39a785cd4b69e78cf0be882ddc8b36643b0bcb5e33e17121fff3da787f44106216b7073b835dc3eee16f737b59166cf81e773b2ae9823a4106d7b4fbe479fa82b69f1fff06809bc3c192d734f86f3824dc1b1e494f04d7834dc1c5e0aaf22a75d53e3ffe0b7f2c07823fa8a9f1fff06d79603c115d694f871790bda929f1fff069f82d7c2e7e093f0bdb822fcbe1d6e4f8671830ccb1767ea13e47826bc1c5e7cf7049687cb4185e172f05979286ca1d6085706749d13a989f0aad06d75d13e186608451ad8883d4165e) (ReplayFast.packedGroup 2 0x263c126e082f335f82b341b1e0be7069b87cbc1c5e0aaf075787ffc115e0a2f06f3830bcfd7e78ff0b9a95afc1a5a08ad0bfb832bca9fe09af06729bd7aa9ff172f059793a9cf91d78ffb07f9cb7c117e0a8f055699fbc2ffd60ff845c832e4157216b90f728279412ca17650672824bc155a1f2d04968e344195e09af06d78373c179e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 2 ||| pos 20 ||| neg 32 ||| pos 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| pos 20 ||| neg 32 ||| pos 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| pos 20 ||| neg 32 ||| pos 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110)) (b1 : f 1 = true) (b2 : f 2 = false) (b20 : f 20 = false) (b32 : f 32 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b110 : f 110 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 40, 65, 76, 79, 90, 110, 113, 123, 168, 193, 206, 221] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| pos 20 ||| neg 32 ||| pos 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 4 ||| 2 ^ 40 ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 221).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h221 : (2 ^ 221 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h4, h40, h65, h76, h79, h90, h110, h113, h123, h168, h193, h206, h221]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 221/2=110 by decide, show 221%2=1 by decide] at ek; simp [b110] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R0.H2 := by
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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b2 : CertH5.Sinz.extAssign p w 2 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b110 : CertH5.Sinz.extAssign p w 110 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b1 b2 b20 b32 b38 b39 b45 b55 b56 b61 b84 b96 b103 b110


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
